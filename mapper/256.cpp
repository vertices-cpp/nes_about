/* FCE Ultra - NES/Famicom Emulator
 *
 * VR02/VT03 Console and OneBus System (Mapper 256)
 * Ported logic from puNES for Submapper support.
 */

#include "mapinc.h"

 // --- puNES 的 Submapper 映射表 ---
static const uint8 m256_cpu_regs[6][4] = {
	{ 0, 1, 2, 3 }, // 0: Normal
	{ 0, 1, 2, 3 }, // 1: Waixing VT03
	{ 1, 0, 2, 3 }, // 2: Power Joy Supermax
	{ 0, 1, 2, 3 }, // 3: Zechess
	{ 0, 1, 2, 3 }, // 4: Sports Game
	{ 0, 1, 2, 3 }  // 5: Waixing VT02
};

static const uint8 m256_mmc3_regs[6][8] = {
	{ 0, 1, 2, 3, 4, 5, 6, 7 }, // 0
	{ 5, 4, 3, 2, 1, 0, 6, 7 }, // 1
	{ 0, 1, 2, 3, 4, 5, 7, 6 }, // 2
	{ 0, 1, 2, 3, 4, 5, 6, 7 }, // 3
	{ 0, 1, 2, 3, 4, 5, 6, 7 }, // 4
	{ 0, 1, 2, 3, 4, 5, 6, 7 }  // 5
};

static const uint8 m256_ppu_regs[6][6] = {
	{ 0, 1, 2, 3, 4, 5 }, // 0
	{ 1, 0, 5, 4, 3, 2 }, // 1
	{ 0, 1, 2, 3, 4, 5 }, // 2
	{ 5, 4, 3, 2, 0, 1 }, // 3
	{ 2, 5, 0, 4, 3, 1 }, // 4
	{ 1, 0, 5, 4, 3, 2 }  // 5
};

static int submapper = 0;

// General Purpose Registers
static uint8 cpu410x[16], ppu201x[16], apu40xx[64];

// IRQ Registers
static uint8 IRQCount, IRQa, IRQReload;
#define IRQLatch cpu410x[0x1] 
#define mmc3cmd  cpu410x[0x5] 
#define mirror   cpu410x[0x6]

// APU Registers
static uint8 pcm_enable = 0, pcm_irq = 0;
static int16 pcm_addr, pcm_size, pcm_latch, pcm_clock = 0xE1;
static writefunc defapuwrite[64];
static readfunc defapuread[64];

// WRAM
static uint8 *WRAM = NULL;
static uint32 WRAMSIZE;

static SFORMAT StateRegs[] = {
	{ cpu410x, 16, "REGC" },
	{ ppu201x, 16, "REGS" },
	{ apu40xx, 64, "REGA" },
	{ &IRQReload, 1, "IRQR" },
	{ &IRQCount, 1, "IRQC" },
	{ &IRQa, 1, "IRQA" },
	{ &pcm_enable, 1, "PCME" },
	{ &pcm_irq, 1, "PCMI" },
	{ &pcm_addr, 2, "PCMA" },
	{ &pcm_size, 2, "PCMS" },
	{ &pcm_latch, 2, "PCML" },
	{ &pcm_clock, 2, "PCMC" },
	{ 0 }
};

// --- Sync 逻辑 ---
static void PSync(void) {
	uint8 bankmode = cpu410x[0xb] & 7;
	uint8 mask = (bankmode == 0x7) ? (0xff) : (0x3f >> bankmode);
	uint32 block = ((cpu410x[0x0] & 0xf0) << 4) + (cpu410x[0xa] & (~mask));
	uint32 pswap = (mmc3cmd & 0x40) << 8;

	uint8 bank0 = cpu410x[0x7];
	uint8 bank1 = cpu410x[0x8];
	uint8 bank2 = (cpu410x[0xb] & 0x40) ? (cpu410x[0x9]) : (~1);
	uint8 bank3 = ~0;

	setprg8(0x8000 ^ pswap, block | (bank0 & mask));
	setprg8(0xa000, block | (bank1 & mask));
	setprg8(0xc000 ^ pswap, block | (bank2 & mask));
	setprg8(0xe000, block | (bank3 & mask));
}

static void CSync(void) {
	static const uint8 midx[8] = { 0, 1, 2, 0, 3, 4, 5, 0 };
	uint8 mask = 0xff >> midx[ppu201x[0xa] & 7];
	uint32 block = ((cpu410x[0x0] & 0x0f) << 11) + ((ppu201x[0x8] & 0x70) << 4) + (ppu201x[0xa] & (~mask));
	uint32 cswap = (mmc3cmd & 0x80) << 5;

	uint8 bank0 = ppu201x[0x6] & (~1);
	uint8 bank1 = ppu201x[0x6] | 1;
	uint8 bank2 = ppu201x[0x7] & (~1);
	uint8 bank3 = ppu201x[0x7] | 1;
	uint8 bank4 = ppu201x[0x2];
	uint8 bank5 = ppu201x[0x3];
	uint8 bank6 = ppu201x[0x4];
	uint8 bank7 = ppu201x[0x5];

	setchr1(0x0000 ^ cswap, block | (bank0 & mask));
	setchr1(0x0400 ^ cswap, block | (bank1 & mask));
	setchr1(0x0800 ^ cswap, block | (bank2 & mask));
	setchr1(0x0c00 ^ cswap, block | (bank3 & mask));
	setchr1(0x1000 ^ cswap, block | (bank4 & mask));
	setchr1(0x1400 ^ cswap, block | (bank5 & mask));
	setchr1(0x1800 ^ cswap, block | (bank6 & mask));
	setchr1(0x1c00 ^ cswap, block | (bank7 & mask));

	setmirror((mirror ^ 1) & 1);
}

static void Sync(void) {
	PSync();
	CSync();
}

// --- 写入处理 ---
static DECLFW(UNLOneBusWriteCPU410X) {
	if (A >= 0x4107 && A <= 0x410A) {
		A = 0x4107 + m256_cpu_regs[submapper][A - 0x4107];
	}
	switch (A & 0xf) {
	case 0x1: IRQLatch = V & 0xfe; break;
	case 0x2: IRQReload = 1; break;
	case 0x3: X6502_IRQEnd(FCEU_IQEXT); IRQa = 0; break;
	case 0x4: IRQa = 1; break;
	default:
		cpu410x[A & 0xf] = V;
		Sync();
	}
}

static DECLFW(UNLOneBusWritePPU201X) {
	if (A >= 0x2012 && A <= 0x2017) {
		A = 0x2012 + m256_ppu_regs[submapper][A - 0x2012];
	}
	ppu201x[A & 0x0f] = V;
	Sync();
}

static DECLFW(UNLOneBusWriteMMC3) {
	if ((A & 0xe001) == 0x8000) {
		V = (V & 0xf8) | m256_mmc3_regs[submapper][V & 0x07];
	}
	switch (A & 0xe001) {
	case 0x8000: mmc3cmd = (mmc3cmd & 0x38) | (V & 0xc7); Sync(); break;
	case 0x8001:
		switch (mmc3cmd & 7) {
		case 0: ppu201x[0x6] = V; CSync(); break;
		case 1: ppu201x[0x7] = V; CSync(); break;
		case 2: ppu201x[0x2] = V; CSync(); break;
		case 3: ppu201x[0x3] = V; CSync(); break;
		case 4: ppu201x[0x4] = V; CSync(); break;
		case 5: ppu201x[0x5] = V; CSync(); break;
		case 6: cpu410x[0x7] = V; PSync(); break;
		case 7: cpu410x[0x8] = V; PSync(); break;
		}
		break;
	case 0xa000: mirror = V; CSync(); break;
	case 0xc000: IRQLatch = V & 0xfe; break;
	case 0xc001: IRQReload = 1; break;
	case 0xe000: X6502_IRQEnd(FCEU_IQEXT); IRQa = 0; break;
	case 0xe001: IRQa = 1; break;
	}
}

static void UNLOneBusIRQHook(void) {
	uint32 count = IRQCount;
	if (!count || IRQReload) {
		IRQCount = IRQLatch;
		IRQReload = 0;
	}
	else
		IRQCount--;
	if (count && !IRQCount) {
		if (IRQa) X6502_IRQBegin(FCEU_IQEXT);
	}
}

// --- APU 处理 ---
static DECLFW(UNLOneBusWriteAPU40XX) {
	apu40xx[A & 0x3f] = V;
	switch (A & 0x3f) {
	case 0x12: if (apu40xx[0x30] & 0x10) pcm_addr = V << 6; break;
	case 0x13: if (apu40xx[0x30] & 0x10) pcm_size = (V << 4) + 1; break;
	case 0x15:
		if (apu40xx[0x30] & 0x10) {
			pcm_enable = V & 0x10;
			if (pcm_irq) { X6502_IRQEnd(FCEU_IQEXT); pcm_irq = 0; }
			if (pcm_enable) pcm_latch = pcm_clock;
			V &= 0xef;
		}
		break;
	}
	defapuwrite[A & 0x3f](A, V);
}

static DECLFR(UNLOneBusReadAPU40XX) {
	uint8 result = defapuread[A & 0x3f](A);
	if ((A & 0x3f) == 0x15 && (apu40xx[0x30] & 0x10)) {
		result = (result & 0x7f) | pcm_irq;
	}
	return result;
}

static void UNLOneBusCpuHook(int a) {
	if (pcm_enable) {
		pcm_latch -= a;
		if (pcm_latch <= 0) {
			pcm_latch += pcm_clock;
			pcm_size--;
			if (pcm_size < 0) {
				pcm_irq = 0x80;
				pcm_enable = 0;
				X6502_IRQBegin(FCEU_IQEXT);
			}
			else {
				uint16 addr = pcm_addr | ((apu40xx[0x30] ^ 3) << 14);
				uint8 raw_pcm = ARead[addr](addr) >> 1;
				defapuwrite[0x11](0x4011, raw_pcm);
				pcm_addr++;
				pcm_addr &= 0x7FFF;
			}
		}
	}
}

// --- 生命周期 ---
static void UNLOneBusPower(void) {
	uint32 i;
	IRQReload = IRQCount = IRQa = 0;
	memset(cpu410x, 0x00, sizeof(cpu410x));
	memset(ppu201x, 0x00, sizeof(ppu201x));
	memset(apu40xx, 0x00, sizeof(apu40xx));

	submapper = 0;
	// CRC 识别
	if ((*(uint32*)&(GameInfo->MD5) == 0x305fcdc3) || (*(uint32*)&(GameInfo->MD5) == 0x6abfce8e)) {
		submapper = 2;
	}
	else if (*(uint32*)&(GameInfo->MD5) == 0x1242da7f) {
		submapper = 4;
	}

	// 关键：如果 ROM 自带 CHR，FCEUX 会自动映射。
	// 但如果是标准 OneBus 无 CHR，需要强制映射 PRG 到 CHR。
	if (CHRsize[0] > 0) {
		SetupCartCHRMapping(0, CHRptr[0], CHRsize[0], 0);
	}
	else {
		SetupCartCHRMapping(0, PRGptr[0], PRGsize[0], 0);
	}

	for (i = 0; i < 64; i++) {
		defapuread[i] = GetReadHandler(0x4000 | i);
		defapuwrite[i] = GetWriteHandler(0x4000 | i);
	}
	SetReadHandler(0x4000, 0x403f, UNLOneBusReadAPU40XX);
	SetWriteHandler(0x4000, 0x403f, UNLOneBusWriteAPU40XX);

	SetReadHandler(0x8000, 0xFFFF, CartBR);
	SetWriteHandler(0x2010, 0x201f, UNLOneBusWritePPU201X);
	SetWriteHandler(0x4100, 0x410f, UNLOneBusWriteCPU410X);
	SetWriteHandler(0x8000, 0xffff, UNLOneBusWriteMMC3);

	if (WRAMSIZE) {
		FCEU_CheatAddRAM(WRAMSIZE >> 10, 0x6000, WRAM);
		SetWriteHandler(0x6000, 0x6000 + ((WRAMSIZE - 1) & 0x1fff), CartBW);
		SetReadHandler(0x6000, 0x6000 + ((WRAMSIZE - 1) & 0x1fff), CartBR);
		setprg8r(0x10, 0x6000, 0);
	}

	Sync();
}

static void UNLOneBusReset(void) {
	IRQReload = IRQCount = IRQa = 0;
	memset(cpu410x, 0x00, sizeof(cpu410x));
	memset(ppu201x, 0x00, sizeof(ppu201x));
	memset(apu40xx, 0x00, sizeof(apu40xx));
	Sync();
}

static void UNLOneBusClose(void) {
	if (WRAM) FCEU_gfree(WRAM);
	WRAM = NULL;
}

static void StateRestore(int version) {
	Sync();
}

void Mapper256_Init(CartInfo *info) {
	info->Power = UNLOneBusPower;
	info->Reset = UNLOneBusReset;
	info->Close = UNLOneBusClose;

	GameHBIRQHook = UNLOneBusIRQHook;
	MapIRQHook = UNLOneBusCpuHook;
	GameStateRestore = StateRestore;
	AddExState(&StateRegs, ~0, 0, 0);

	if (info->ines2) {
		WRAMSIZE = info->wram_size + info->battery_wram_size;
	}
	else {
		WRAMSIZE = 8192;
	}

	if (WRAMSIZE == 0) WRAMSIZE = 8192; // 兜底
	WRAM = (uint8*)FCEU_gmalloc(WRAMSIZE);
	SetupCartPRGMapping(0x10, WRAM, WRAMSIZE, 1);
	AddExState(WRAM, WRAMSIZE, 0, "WRAM");

	if (info->battery) {
		info->SaveGame[0] = WRAM;
		info->SaveGameLen[0] = WRAMSIZE;
	}
}