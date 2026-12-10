module

public import LeapsInBounds.Proofs.AffineGeneralSeven.Witness
import Mathlib.Tactic

/-! # Relabeling certificates for six-line prefixes

Each entry records the fifteen new signs, the index of a representative
and the signed permutation carrying it to the full word. Lean checks
all relabelings as well as equality with the admissible suffix spectrum. -/

namespace LeapsInBounds.Proofs.AffineGeneralSeven

private theorem row8 : Complete 8 :=
  complete_of_check 8 28
    0xfffe59a3fff1684fff85a83ffc16bcfbf05b63edc16f4fb305c43ff8172cfbe05d23ed81764fb205e03e88179cf2205ee348817d4ffc05fc3ef0180cfb4060a3ec01844fa006183c80187cd2006263e0018b4f000634340018ece000642300019248000650000001da (by decide +kernel)

private theorem row524296 : Complete 524296 :=
  complete_of_check 524296 25
    0x3fff966efffd19bfffe3a6dfff0de57efc35b9fb70c797ecc1d39ffe0a273ef8282cfb6092b3ec81d1dfa207407c881ce5ffc0209bef00c4efb4032fbec00cdafa0033dbc800eeef800344bc000f26e0004249800537420014d600005356 (by decide +kernel)

private theorem row786440 : Complete 786440 :=
  complete_of_check 786440 24
    0xfffe5a2bfff3a83fff8ea7fffc37b1fbf0d757edc3201fb307637ff828b8fbe0a123ed824c8fb2075c7e881d55ffc0168bef009cafb4028ebec00a8efa002aabe000ac678015071a00540028014f9180053c820014eb00005390 (by decide +kernel)

private theorem row851976 : Complete 851976 :=
  complete_of_check 851976 28
    0xfffe5a9bfff37abfff8df1fffc37e3fbf0d7c7edc321dfb307717ff82ab0fbe0a903ed82650fb2076a7ff0056a7fc150abef009ae7bc1534bed00a1e7b41549bec00a567b015509e405518690153f0a4054e078015311a0054a8280152318005470200151500005438 (by decide +kernel)

private theorem row868360 : Complete 868360 :=
  complete_of_check 868360 26
    0xfffe5b0bfff35cffff8d7afffc3607fbf106c7edc3eecffe0aa53ef82a24fb6098d3ff0054e7fc1503bef009927bc152d9af055cefb402809ed0550a6b415819a50563e29415851a4055f829015771a0055c0280156918005588200155b00005550 (by decide +kernel)

private theorem row901128 : Complete 901128 :=
  complete_of_check 901128 19
    0x3fff96defffcc7efffe3217fff0c8cfefc3ef5ffe0b153ef82c00ffc01459ff053d6fbc02569ef0547e6bc15658af056f429c15b60a5056bc29015a80a005684200159a0000564c (by decide +kernel)

private theorem row1032200 : Complete 1032200 :=
  complete_of_check 1032200 17
    0x3fff96fafffc753fffe1da3fff0776fff81df7ffc00819ff053823fc16030bf057f02bc15f50b7057b829c15e70a50578029015d90a00574820015cb00005710 (by decide +kernel)

private theorem row860168 : Complete 860168 :=
  complete_of_check 860168 34
    0xfffe5c59fff97dafffca295fff081ffff8a305ffe059bfff0aae5ffc0563fbf0aa75efc0547fb70b175edc050ffb307785ecc01ff7fd1508def454077b514f3dec4537b79116089a44580629115f39ff0598e7bc16571ed059407b016491e405908690163b0a4058d0780162d1a005898280161f18005860200161100005828 (by decide +kernel)

private theorem row876552 : Complete 876552 :=
  complete_of_check 876552 35
    0x3fff97327ffe5fdbfff28357ffc311fffe28517ff8270fffc2a497ff0269fefc2a2d7bf0262fedc2c097b70254dff454cb7bd152bdaf455c77b5151ddad4558f69515c28a5456ee69115fa8a4457b27fc165c9ef05afa6bc16b79ed05aac6b416a41a505a7429416961a405a3c29016881a005a04280167a180059cc200166c00005994 (by decide +kernel)

private theorem row909320 : Complete 909320 :=
  complete_of_check 909320 27
    0x3fff974e7ffe604bfff24b57ffc32dfffe24d17ff828cfffc26597ff0285fefc263d7bf027edff4551f7bd1540daf455ff2bd15918a74562a29515b48a4457967fc16559ef05ac26bc16a98af05a8a29c169b8a505b8629016d50a005b3820016c700005b00 (by decide +kernel)

private theorem row1040392 : Complete 1040392 :=
  complete_of_check 1040392 27
    0x3fff976a7ffe60bbfff1d337ffc334fffe1d877ff82a1fffc1dbf7ff0293dff4554a3fd154b8bf455122bd15838b7454f629d157c8a5456b629115de9ff0593a3fc16478bf059022bc16948b7058e629c168d8a505b6a29016fd8a005bc420016ea00005b8c (by decide +kernel)

private theorem row1044488 : Complete 1044488 :=
  complete_of_check 1044488 29
    0x3fff97867ffe6128fff989efffc745dfff0cef3ffc342fffe1d6b7ff82a8cffe0abf3fd950c8bf654162dd94fe8ff454da2fd152f8af455d62dd15288a7455ba29515a68a44575e3fc16328bf058ae2bc16868b70589229c167f8a505b4e29016f68a005c4a200170600005bfc (by decide +kernel)

private theorem row1046536 : Complete 1046536 :=
  complete_of_check 1046536 27
    0x3fff97a27ffe6198fff98ba2ffe63cbfff1cfb7ffc3b9cfff0f1f2ffc422cbf7538a2ddd4db8bf653de2dd94f08bf454862bd15678b74546a29d15608a54567e29115d08bf058762bc16788b70585a29c16718a505b3229016ef8a005c2e200172080005c50 (by decide +kernel)

private theorem row1047560 : Complete 1047560 :=
  complete_of_check 1047560 19
    0x3fff97be7ffe6208fff98d62ffe6438b7f992a2dde0710b7753522dd94e98b74544e29d15598a54566229115c98b70583e29c166a8a505b1629016e88a005c12200171980005c9e (by decide +kernel)

public theorem class8 : ∀ b ∈ extensions 10 10 8, Complete b := by
  have known : extensions 10 10 8 = [8,524296,786440,851976,868360,901128,1032200,860168,876552,909320,1040392,1044488,1046536,1047560] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row8
  · exact row524296
  · exact row786440
  · exact row851976
  · exact row868360
  · exact row901128
  · exact row1032200
  · exact row860168
  · exact row876552
  · exact row909320
  · exact row1040392
  · exact row1044488
  · exact row1046536
  · exact row1047560

private theorem row136 : Complete 136 :=
  complete_of_check 136 30
    0xfffe651bfff2dd0fff8b7b3ffc2e08fbf0b893edc2e40ffe0b973ef82e78f3e0bac3ed82e94f360bb33c982ee8d260bc13c881cadd2207247ff01e92fbc07cebcf0201afb407dcbcd02052f240822b4902f20f200829b4802f3cf000830b4002f58e00086fb0002f748000b69c00004ea (by decide +kernel)

private theorem row524424 : Complete 524424 :=
  complete_of_check 524424 25
    0x3fff9962fffd155fffe3a51fff0dde7efc359dfb70c727ff82880fbe0a043cf827d8fb609243cd82458f2608b43c881cc9ffc0202bef00c32f3c038abed00ca2f34039fbc900eb6f2003b4bc000f0ae00041d9800581a2001729000053aa (by decide +kernel)

private theorem row16520 : Complete 16520 :=
  complete_of_check 16520 32
    0xfffe65fbfff4688fff91a93ffc46c0fbf11b73edc46f8ffe11c53ef84730f3e11da3ed8474cf3611e13c9847a0d2611ef3ff01e5afbc07c0bcf01fe2e3c084cbed01f56f34080db8d0214ef24081bb49038d2e24085ab0903b56e040861b0103b8e8040b46c01010d6e000868b0003bc68000b5bc000092e (by decide +kernel)

private theorem row540808 : Complete 540808 :=
  complete_of_check 540808 29
    0x3fff999afffd116fffe4477fff101d3efc4058fb70f523ff82864fbe09fd3cf827bcfb6091d3cd8243cf2608ad3ff007eefbc0305bcf00e0ee3c03f3bed00c86f340398b8d01006f2403a6b8901022e04040f981057c6204173700105842e000416980057fe200173000005452 (by decide +kernel)

private theorem row606344 : Complete 606344 :=
  complete_of_check 606344 28
    0xfffe66dbfff4029fff90117ffc4195fbf10577edc3eb4ffe0a973ef829ecf3e0a743ed825fcf3609783ff007d2fbc02febcf00df2e3c03ec98f05756fb4031abcd00e46e3403fa98d0577261415e388505d3060415ea88105d14004166b980057e2200173e0000556a (by decide +kernel)

private theorem row868488 : Complete 868488 :=
  complete_of_check 868488 29
    0x3fff99d2fffcd03fffe342bfff0d11fefc4179fb70fb43ff82a78fbe0a823ed82618ffc014c9ff053f2fbc025d9ef0549a6bc156c98f05692fb402799ed054ee6b4157a98d056ae69415888a505de661415b288505dbc60415b988105da0004176118005702200175a00005d66 (by decide +kernel)

private theorem row639112 : Complete 639112 :=
  complete_of_check 639112 20
    0xfffe67bbfff3d19fff8f4d7ffc3ea1fbf0f9a7ff82c1cfbe0af23cf82bacffc01edbef00bdef3c0375b8f00f9663c15ce88f05e6421c179208505e2c204178400105b1a200177d00005666 (by decide +kernel)

private theorem row901256 : Complete 901256 :=
  complete_of_check 901256 23
    0x3fff9a0afffcc3ffffe311bfff0c4dfefc3e85ffe0b0e3ef82be4ffc013e9ff053bafbc024f9ef054626bc155e8af05d7663c159d88f05eaa29c176b88705ee2294177288505efe20417b500105eb820017a700005e9a (by decide +kernel)

private theorem row1032328 : Complete 1032328 :=
  complete_of_check 1032328 20
    0xfffe689bfff1b57fff86eafffc1be3ffe06fffff001ea7fc14d98ff05cb22fc17338af05d0623c17808b705cea29c174888705e1e294174f88505e3a204179580105f28200179c80005f0c (by decide +kernel)

private theorem row876680 : Complete 876680 :=
  complete_of_check 876680 36
    0xfffe6909fff9ab2fffc9e35fff12f3fff89ea5ffe116bfff0a6f5ffc114ffbf0a685efc1133fb70ae65edc10fb7fd162edef4589f6bd1682ded458676b51674da545f6729517eedff060e87bc18331af060b063c18251ed060786b4181718d0604069418090a50600861417fb08505fd060417ed08105f9800417e598005f6020017d100005d9e (by decide +kernel)

private theorem row909448 : Complete 909448 :=
  complete_of_check 909448 30
    0xfffe6979fff9acefffc9035fff1363fff890a5ffe11dbfff09735ffc11bffbf096c5efc11a37fd1643def458f36bd1690caf45a7b29d180aca545ff37fc18951ef062386bc18870af0621163c187908f061d929c186b08706190294185d08506158204184f0010613a200184100005ed2 (by decide +kernel)

private theorem row1040520 : Complete 1040520 :=
  complete_of_check 1040520 29
    0x3fff9a7a7ffe6babfff1b3b7ffc4dffffe1b8f7ff8484fffc1bc77ff047ddff4592b3fd1651cbf45ab32bd16a5cb74607f29d1818ca5460477fc18df4ff062652fc18924af0622d23c187d4b70635029c18cd0870631829418bf085062e020418b1001062a820018a300006270 (by decide +kernel)

private theorem row1044616 : Complete 1044616 :=
  complete_of_check 1044616 31
    0x3fff9aaf7ffe6c18fff9b5afffc6c7dfff13a53ffc48e7ffe1b737ff848bcffe12553fd96624bf6596d2dd983bcff459632fd16bd4af45ad92dd1834ca7460b72951826cff060f92fc18374af060c123c18294b70644929c190b4870641129418fe085063f520418f6401063bd20018e9000063a1 (by decide +kernel)

private theorem row1046664 : Complete 1046664 :=
  complete_of_check 1046664 29
    0x3fff9a937ffe6c88fff9b762ffe6ebbfff1b037ffc4e24fff121d2ffc4804bf759352ddd8e14bf659512dd9896cbf45abd2bd16a84b74623f29d1888ca5461eb2fc18224af0606d23c18144b70636929c18d34870631529418cc485062f920418b7401062a520018b040006289 (by decide +kernel)

private theorem row1047688 : Complete 1047688 :=
  complete_of_check 1047688 20
    0xfffe68fdfff9b3e3ffe6e48bff9bca2dfe6f98b7781e02ddd4d70b765ca82dd17310a745cfc295177e0b705ce029c174608705d34294178508505e30204179300105e6820017d040005f25 (by decide +kernel)

public theorem class136 : ∀ b ∈ extensions 10 10 136, Complete b := by
  have known : extensions 10 10 136 = [136,524424,16520,540808,606344,868488,639112,901256,1032328,876680,909448,1040520,1044616,1046664,1047688] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row136
  · exact row524424
  · exact row16520
  · exact row540808
  · exact row606344
  · exact row868488
  · exact row639112
  · exact row901256
  · exact row1032328
  · exact row876680
  · exact row909448
  · exact row1040520
  · exact row1044616
  · exact row1046664
  · exact row1047688

private theorem row392 : Complete 392 :=
  complete_of_check 392 23
    0x3fff9c02fffd0753ffe3a35fff0dd77efc3581ffe0dc97ef83565f3e0d5274f8352dd2e0d2f749831add22071d7ff01e76fbc07c7bcf01ffed3c0e11b4b0389ad240e3bb480390ad000e49b0003be28000b62c00007a6 (by decide +kernel)

private theorem row16776 : Complete 16776 :=
  complete_of_check 16776 27
    0x3fff9c1efffd46a7ffe4e55fff13567efc4c09ffe13487ef84bedf3e12f474f84bb5d2e12d17498494dffc078fbef01ee6f3c07f1b4f0382ae3c0845b0f03ae6d2c0e1fb0b03b1ed240e2db0903b3ac040edca0102cff004049eb0003baa8000b54c0000bce (by decide +kernel)

private theorem row49544 : Complete 49544 :=
  complete_of_check 49544 26
    0xfffe70ebfff4d11fff93527ffc4e45fbf138a7ff851b9fbe14287cf85085d3e141a74b84ff9ffc0788bef01ecaf3c07eab4f0380ee3c083eb0f03aca83c0b23f4b03862c2c0ec0a0b02cab80c0b31c03015368040b38c01013ca8000b4dc0000dc6 (by decide +kernel)

private theorem row115080 : Complete 115080 :=
  complete_of_check 115080 21
    0x3fff9c56fffcdc57ffe374dfff0e897efc3a09ffe11927ef8462df3e118474f844f9ffc0781bef01eaef3c07e3b4f037f2e3c0837b0f03aae83c0b1cc0f0164e01c0585803015c2004052a80000f86 (by decide +kernel)

private theorem row639368 : Complete 639368 :=
  complete_of_check 639368 20
    0xfffe71cbfff390dfff8e4a7ffc3be5fbf0eeb7ff82d88fbe0b543cf82d34ffc01e6bef00bc2f3c036eb8f00f7a63c15c788f05f1a03c172888705f3601c171a80305c1600416e98000572a (by decide +kernel)

private theorem row901512 : Complete 901512 :=
  complete_of_check 901512 22
    0xfffe723bfff2f3ffff8bd6fffc2f77fbf0ef27ff82da4fbe0b5b3ff004de7fc14e7bef009227bc15119af0555e2bc175698f0565a23c17a380f05f1829c176488705ec601c189f003063a200418a280005f26 (by decide +kernel)

private theorem row1032584 : Complete 1032584 :=
  complete_of_check 1032584 19
    0x3fff97d7fffc626fffe18effff0649fff81943ffc00739ff0534a3fc14e70bf054442bc155708f0565803c15c70b70583429c166808705b0c01c16e600305c08004171700005ca1 (by decide +kernel)

private theorem row909704 : Complete 909704 :=
  complete_of_check 909704 28
    0xfffe72a9fff9cc6fffc82a5fff0ed5fff88315ffe0f0dfff08705ffc1079fbf08695efc105d7fd16075ef458016bd15f94af4570529d17db1ff05cb07bc17331af05d042bc175d18f05e0023c17aa00f05e7529c17d40870611001c18a6003063b000418b080005f42 (by decide +kernel)

private theorem row1040776 : Complete 1040776 :=
  complete_of_check 1040776 27
    0x3fff97bb7ffe738bfff187f7ffc3bc7ffe18d37ff83ca7ffc190b7ff04255ff453803fd14f50bf4547c2bd15650b74586c29d16761ff053643fc14ee0bf054602bc155e08f0567403c15ce0b70585029c166f08705b2801c16ed00305c24004172140005c69 (by decide +kernel)

private theorem row1044872 : Complete 1044872 :=
  complete_of_check 1044872 29
    0x3fff979f7ffe73f8fff9d52fffc618dfff0cf93ffc2ab7ffe18b77ff83454ffe0ac93fd950a0bf654d02dd96300ff4540c2fd152d0af455cc2dd16290a745a103fc14fc0bf054982bc156c08f0569003c15d50b70588829c167d08705b4401c16f400305c4d004170c40005c15 (by decide +kernel)

private theorem row1046920 : Complete 1046920 :=
  complete_of_check 1046920 27
    0x3fff97837ffe7468fff9d6e2ffe769bfff18477ffc3374fff0a912ffc2964bf755452ddd64c0bf655242dd96450bf455082bd15810b7458f829d16920bf054ec2bc157a08f056ac03c15dc0b7058dc29c168b08705b6001c16fe40305bdd00416f040005ba5 (by decide +kernel)

private theorem row1047944 : Complete 1047944 :=
  complete_of_check 1047944 17
    0x3fff97137ffe74d8fff9d8a2ffe7708b7f9dde2dde07f0b7753782dd96094b74580929d15fb4b7057d129c15ed4870579901c15df4030576100415d140005729 (by decide +kernel)

public theorem class392 : ∀ b ∈ extensions 10 10 392, Complete b := by
  have known : extensions 10 10 392 = [392,16776,49544,115080,639368,901512,1032584,909704,1040776,1044872,1046920,1047944] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row392
  · exact row16776
  · exact row49544
  · exact row115080
  · exact row639368
  · exact row901512
  · exact row1032584
  · exact row909704
  · exact row1040776
  · exact row1044872
  · exact row1046920
  · exact row1047944

private theorem row904 : Complete 904 :=
  complete_of_check 904 24
    0xfffe77ebfff463dfff8e867ffc3741ffe0dc277f836edd7e0dad74f83511d6e0d9874b834a1d260c6474881c59ffc0718b7f0319ad7c0d2ab4f0366ad6c0d46b4b036bed240dbdb4803712d000dd2b0003a22800119180001e12 (by decide +kernel)

private theorem row17288 : Complete 17288 :=
  complete_of_check 17288 27
    0x3fff9e16fffd4717ffe4e39fff134f7ff84d05dfe133a75f84cb1d3e12e675b84c5dd2e12ca74984931ffc0711b7f0317ed7c0d23b4f0364ec3c0e5eb5b034fed2c0da8b0b039b2d240db6b09039cec040e7aa01045f20040879b0003a06800118a80001eba (by decide +kernel)

private theorem row50056 : Complete 50056 :=
  complete_of_check 50056 26
    0xfffe78cbfff4d2dfff93597ffc4e61ffe146777f85181d7e145274f8504dd6e143d74b84fddffc070ab7f03162d7c0d1cb4f03632c3c0e57a0f04582d6c0d38b4b03686c2c0e65a0b0459e80c116e8030267e8041175801022fe800118380001f9a (by decide +kernel)

private theorem row181128 : Complete 181128 :=
  complete_of_check 181128 27
    0x3fff9e4efffd1c23ffe46b4fff11a63ff8467cdfe11f335f84970d6e139e3ff0198adfc0befa7f04202d7c0c9ea5f0427287c10d4a0f04486d6c0cbaa5b042c686c10e2a0b044a284c10f08130527680c112f80303f1a804113680103c0a800113d800037fe (by decide +kernel)

private theorem row115592 : Complete 115592 :=
  complete_of_check 115592 19
    0x3fff9e6afffcdcc7ffe3769fff0e907ff841c8dfe107935f84254d3e10cd3ff01c0edfc0c51b5f03456d3c0d85b0f0394283c115980f02c8201c0ab7803028e6004093d800020ea (by decide +kernel)

private theorem row246664 : Complete 246664 :=
  complete_of_check 246664 22
    0xfffe7a1bfff2e50fff8b7f3ffc2de0ffe0b7137f82fa0d7e0c973ff01952dfc0be1a7f03144d7c0c90a5f0345487c0d8501f037f083c0e5000f03aac05c0eff00703d6804c0fc3003040a20040f5d80003aba (by decide +kernel)

private theorem row508808 : Complete 508808 :=
  complete_of_check 508808 20
    0xfffe5f93fff1720fff85ac3ffc1694ffe059e37f8196cffc0597b7f019509fc070307f01e040fc07ab01f01f8c03c0837037021d805c08bc007024e804c099c003028d80040ab400002c74 (by decide +kernel)

private theorem row1033096 : Complete 1033096 :=
  complete_of_check 1033096 21
    0x3fff81bffffc03b3ffe007cfff00113ff80028ffc00039ff001cc3fc013707f007982fc024803f00bc007c036e00f00f782dc04320370126c05c04ef0070149c04c054a003015b400405820000164d (by decide +kernel)

private theorem row1041288 : Complete 1041288 :=
  complete_of_check 1041288 27
    0x3fff81a37ffe0d53fff01087ffc0a43ffe00987ff808f3ffc00607ff00881ff402043fd01450bf409582dd04401ff001e83fc013e07f007b42fc024f03f00bdc07c037500f00f942dc04390370128805c04f6007014b804c0551003015d0004058c40001615 (by decide +kernel)

private theorem row1045384 : Complete 1045384 :=
  complete_of_check 1045384 29
    0x3fff81877ffe0dc0fff8648fffc0491fff02ac3ffc1763ffe00b47ff80960ffe05843fd815a0bf609ac2dd84550ff4054c2fd02640b7411383fc014c07f007d02fc025d03f00bf807c037c00f00fb02dc0447037012a405c04fd007014d404c0558003015f90040577400015c1 (by decide +kernel)

private theorem row1047432 : Complete 1047432 :=
  complete_of_check 1047432 26
    0xfffe053dfff83a83ffe1a00bff8ae0fffc0571fff02e43ffc1840bff0a752fdc2950b7711fc2fd82870b7611c42fd02800b7411a82fc027903f00c6807c039100f00fe82dc04630370131405c05120070151904c053f403014e10040531400014a9 (by decide +kernel)

private theorem row1048456 : Complete 1048456 :=
  complete_of_check 1048456 17
    0x3fff80df7ffe1060fff86f02ffe2d40b7f90b92dde0860b77109d2dd84204b7410652dc04124370102d05c040440700ff504c03f640300fbd00403e840000f85 (by decide +kernel)

public theorem class904 : ∀ b ∈ extensions 10 10 904, Complete b := by
  have known : extensions 10 10 904 = [904,17288,50056,181128,115592,246664,508808,1033096,1041288,1045384,1047432,1048456] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row904
  · exact row17288
  · exact row50056
  · exact row181128
  · exact row115592
  · exact row246664
  · exact row508808
  · exact row1033096
  · exact row1041288
  · exact row1045384
  · exact row1047432
  · exact row1048456

private theorem row968 : Complete 968 :=
  complete_of_check 968 27
    0x3fff9ea2dffe873bfff4621dffd17a7ffe39fddff8e7877fa39c5d7e8e6a75ba3971dfe0db475f83699d3e0d3d75b83645d2e0d2174983175d22070f77f0493ad7c12ccb4f04c66d6c12e8b4b04cbad24133cb4804d0ed001351b0004e42800146e80001e2e (by decide +kernel)

private theorem row17352 : Complete 17352 :=
  complete_of_check 17352 30
    0xfffe7afb7ffa1eafffd42b77ff4f95fff938777fe4e01dfe937975fa4dc9d6e936477f84ccdd7e132574f84b7dd6e131074b84b0dd26124577f0491ed7c12c5b4f04c4ac3c1366b5b04b86d2c1327b0b04dd2d241335b0904deec041382a0104f8a0040880b0004e26800142880001ed6 (by decide +kernel)

private theorem row50120 : Complete 50120 :=
  complete_of_check 50120 29
    0x3fff9edadffe881bfff4bf9dffd2b17ffe4c15dff92b877fa5245d7e948a75ba51f1dfe145975f8512dd3e140c75b850d9d2e13f077f04902d7c12beb4f04c2ec3c135fa0f05312d6c12dab4b04c82c2c136da0b0532e80c13d48030269a80413db8010231a800142180001fb6 (by decide +kernel)

private theorem row181192 : Complete 181192 :=
  complete_of_check 181192 30
    0xfffe7bdb7ffa222fffd1c937ff4890fff91b437fe483cdfe920835fa49c4d6e93ac37f84804d7e126a35b84e94dfc11faa7f04900d7c1263a5f04af887c130b20f04d7cd6c127fa5b04fac86c143120b051dc84c13bf8130529280c13c680303f3680413cd80103c26800141a8000381a (by decide +kernel)

private theorem row115656 : Complete 115656 :=
  complete_of_check 115656 21
    0x3fff9f12dffe88fbfff3571dffccec7ffe358ddff8cf377fa4238d7e90aa37f8421cd7e10a334f8436cdfc108035f04270d3c10d430f0448483c116000f02c9e01c0abe80302902004094480002106 (by decide +kernel)

private theorem row246728 : Complete 246728 :=
  complete_of_check 246728 24
    0xfffe7cbb7ffa25afffcb9b37ff3064fff8b8637fe3010dfe8bfd35fa32b0dfe0bf635f83294dfc0bef27f03160d7c0c9e25f0347087c0d8c01f0380c83c0e5700f03ac805c0f0600703d8404c0fca003040be0040f6480003ad6 (by decide +kernel)

private theorem row508872 : Complete 508872 :=
  complete_of_check 508872 21
    0x3fff9800dffe6af3fff173cdffc6933ffe16ccdff867737fa19c0dfe066937f019889fc070a07f01e200fc07b201f01fa803c083e037021f405c08c30070250404c09a3003028f40040abb00002c90 (by decide +kernel)

private theorem row185288 : Complete 185288 :=
  complete_of_check 185288 37
    0x3fff9f4adffe89da7ffa2aefffd1d037ff48ac9ffd1e67ffe46ecdff921d27fe47b5dfe921627fa4954d7e927825fa4b4cd6e93b325ba50009fc924e25f24b3087c931925b24fe486c943f21324e7204c90fd67f0491c97c12c521f04c4883c136625b04fc886c143820b051f884c13a3813052a080c13aa80303f8a80413b180103c7a80013fe8000386e (by decide +kernel)

private theorem row250824 : Complete 250824 :=
  complete_of_check 250824 31
    0x3fff9f66dffe8a4a7ffa2cafffcba237ff30809ffcbb87ffe2e34dff8c1227fe2efddfe8c0b27fa31b4d7e8cb325fa34c49fc8c6625f234a887c8d9a01f2384405c8f1401323f609fc0c5f25f0348c87c0d9301f0382883c0e5e00f03ae405c0f0d00703da004c0fd1003040cc0040f7280003b0e (by decide +kernel)

private theorem row512968 : Complete 512968 :=
  complete_of_check 512968 30
    0xfffe60737ff9ad89ffe7343fff1758dffc69a27ff1cb4fff85ba37fe1a149ff872637fa19f89fe871f27f21c601fc879d03f21f1c07c87ff0372224805c88d8013226e09fc071107f01e3c0fc07b901f01fc403c08450370221005c08ca0070252004c09aa003029100040ac200002cac (by decide +kernel)

private theorem row521160 : Complete 521160 :=
  complete_of_check 521160 32
    0xfffe60e37ff9af49ffe73b07ff8351fffc5dd37ff1a849ffc5ec47ff0199fff85c137fe1a309ff85f347fe01b51fd85f843f617fd0dd86ae47f21e900fc87ce01f220180dc88990172237c04c89bf07f01e580fc07c001f01fe003c084c0370222c05c08d10070253c04c09b10030292c0040ac900002cc8 (by decide +kernel)

private theorem row1045448 : Complete 1045448 :=
  complete_of_check 1045448 35
    0x3fff816b7ffe0e30fff86641ffe2103fff01407ffc0b20fff05f41ffc0c87ffe00d07ff809d0ffe05bc1ff80cf4ff605a01fd82090bf609c80fd83130b7611700dd84be07f208080fc830c01f20e280dc84b70172142c04c856947f007ec0fc030501f00e0c03c03f3037012c005c0504007014f004c05624030156d004055440001535 (by decide +kernel)

private theorem row523208 : Complete 523208 :=
  complete_of_check 523208 29
    0x3fff9854dffe6c427ff9d081ffe0db43ff8389fffc5e437ff1aa59ffc5e547ff017d0ffc05843f718350ddc6bc43f618190dd86b543f21f7007c88140372229c05c88ed013227340fc07d501f0203403c08530370228005c08e60070255804c09c6003029480040ad000002ce4 (by decide +kernel)

private theorem row1047496 : Complete 1047496 :=
  complete_of_check 1047496 35
    0x3fff81337ffe0f10fff869c1ffe2170bff8afc0ffe34b3fff01787ffc0c00fff06311ffc0c14bff06150ffc0ba4bf70a8c0fdc3360b7712180ddc4e10bf60a380fd832f0b7611e00dd84da03f20ca007c839f0372134c05c8523413214390fc032101f00e6003c04010370133005c051c4070145504c05074030140100404f9400013c9 (by decide +kernel)

private theorem row524232 : Complete 524232 :=
  complete_of_check 524232 19
    0x3fff98a8dffe6d927ff9d5c1ffe19143ff86610dfe20f4377834c0ddc73a43761ccd0dc88b50172245c04c89f7037022b805c0910007025e404c09f0003029d40040aec00002d38 (by decide +kernel)

private theorem row1048520 : Complete 1048520 :=
  complete_of_check 1048520 24
    0xfffe030dfff84343ffe1c307ff88b02ffe2db03ff8d802dfe3da437f8f4d2dde08d037782882ddc3cc43770ef92dd83c543760edd0dc83b041720e8904c838d43700ea505c039b40700e5104c038640300dfd004037840000dc5 (by decide +kernel)

public theorem class968 : ∀ b ∈ extensions 10 10 968, Complete b := by
  have known : extensions 10 10 968 = [968,17352,50120,181192,115656,246728,508872,185288,250824,512968,521160,1045448,523208,1047496,524232,1048520] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row968
  · exact row17352
  · exact row50120
  · exact row181192
  · exact row115656
  · exact row246728
  · exact row508872
  · exact row185288
  · exact row250824
  · exact row512968
  · exact row521160
  · exact row1045448
  · exact row523208
  · exact row1047496
  · exact row524232
  · exact row1048520

private theorem row1000 : Complete 1000 :=
  complete_of_check 1000 26
    0xfffe7e0b7ffa2e6d7fe999bfff4605dffd17375ff45b1d7ed16575bb4579d7e8e6375ba3955d7e0d9f74f834d9d6e0d8a74b83469d260c5674881c21d7c13f9b4f050fed6c1415b4b05152d241462b48051a6d001395b0004d5a800134880001e4a (by decide +kernel)

private theorem row17384 : Complete 17384 :=
  complete_of_check 17384 29
    0x3fff9f9edffe8c0b5ffa682fffd42477ff4f79d7fd3d775fb5325d6ed4c6f5fa4dadd6e935d75f84c79d3e12d875b84c25d2e12bc749848f9d7c13f2b4f050e2c3c147eb5b0503ad2c144db0b05232d24145bb090524ec0412b5a0104aba0040887b0004c0a80012fb80001ef2 (by decide +kernel)

private theorem row50152 : Complete 50152 :=
  complete_of_check 50152 28
    0xfffe7eeb7ffa31ed7fe9a7bfff4bdddffd2aa75ff4a71d7ed4be75bb5337d7e948375ba51d5d7e144474f85015d6e142f74b84fa5d7c13ebb4f050c6c3c1477a0f0532cd6c1407b4b0511ac2c1485a0b052ff80c1299803026b680412a78010233680012f480001fd2 (by decide +kernel)

private theorem row181224 : Complete 181224 :=
  complete_of_check 181224 28
    0xfffe7f5b7ffa33ad7fe9aebfff475cdffd23235ff4a8dd7ed29b35bb4f58d7e928d35ba4f20d7e128635b84f04d7c127f25f04b6887c132020f04db4d6c13baa5b0501c86c144620b0521484c1284813052ae80c128b80303f52804129280103c4280012ed80003836 (by decide +kernel)

private theorem row115688 : Complete 115688 :=
  complete_of_check 115688 19
    0x3fff9ff2dffe8d5b5ffa6d6fffcd5577ff3395d7fccd775fb431dd7e90bf35f842e0d3e10e935f042c4d3c10e230f044a083c116700f02cba01c0ac58030291e004094b80002122 (by decide +kernel)

private theorem row246760 : Complete 246760 :=
  complete_of_check 246760 21
    0x3fffa00edffe8dcb5ffa6f2fffcba937ff309cd7fccde75fb3358d7e8cc835f83304d7c0cba25f034e087c0da101f0386083c0e6500f03b0005c0f1b00703dbc04c0fdf003040da0040f6b80003af2 (by decide +kernel)

private theorem row185320 : Complete 185320 :=
  complete_of_check 185320 38
    0xfffe80ab7ffa38e9ffe90db5ffa70e97fe9edbfff4778dffd23a67ff477dd7fd23365ff4761d7ed2a925fb4bd8d6ed3dd25bb508cd7e929425fa4bbcd6e93cf25ba507097c92e821f24cb896c941521b2515084c925a8132441197c12e121f04c9c83c137425b0503886c144d20b0523084c1268813052ca80c126f80303fa6804127680103c9680012d18000388a (by decide +kernel)

private theorem row250856 : Complete 250856 :=
  complete_of_check 250856 30
    0xfffe811b7ffa3aa9ffe914b5ffa72a97fe9f4bfff2ec0dffcc2f67ff2ec5d7fcc2865ff2ea9d7ecce425fb3550d7e8ccf25fa353497c8d4621f236bc07c8e2601723ca404c8fed25f034fc87c0da801f0387c83c0e6c00f03b1c05c0f2200703dd804c0fe6003040f60040f7980003b2a (by decide +kernel)

private theorem row187368 : Complete 187368 :=
  complete_of_check 187368 38
    0xfffe818b7ffa3c69ffe91bb5ffa74697fe9fba1ffa85efffd1e537ff48b19ffd1d175ff489597fd1ca61ff470dd7ed2b025fb4bf487ed34a35bb4f9096ed42a21bb51c087cd34321b351a484cd19d8133444987c933c21b2518884c91f18132442d87c133520f04dec86c145b20b0524c84c11ff813052e680c120680303fde804121480103cce8001253800038c2 (by decide +kernel)

private theorem row252904 : Complete 252904 :=
  complete_of_check 252904 33
    0x3fffa07edffe8f8a7ffa48ad7fe9d8a5ffa80a87fea1ebfff2edcdffcc2167ff2e8dd7fcc1a65ff2e7187fcb9575fb33ac97ecd5b21fb372c87ccdc401f3390805ccf450133402487c8dbd01f238ec05c8f3e0132400887c0db601f038b483c0e7300f03b3805c0f3000703df404c0ff4003041120040f8080003b46 (by decide +kernel)

private theorem row261096 : Complete 261096 :=
  complete_of_check 261096 30
    0xfffe826b7ffa3fe9ffe929b5ffa77e97fea09a1ffa89607fe0fe7fff1cb9dffc69b67ff175dd7fc69465ff174187fc5c941ff00f107dc62241771b4507ccbcb417330ed04cccff41f22f1105c8c34413233e107c0e3400f03b5405c0f3700703e1004c0ffb003041200040f8e80003b7e (by decide +kernel)

private theorem row523240 : Complete 523240 :=
  complete_of_check 523240 30
    0xfffe61c37ff9b2c9ffe74907ff83a50ffe0f041ff83ddfffc5eb37ff1a899ffc5de47ff01450ffc04a41ff010d0fdc61441f7186d0ddc6c341771b2907cc8290173240804cc9e201f2208805c88fb0132276c07c081b00f0216805c08f40070257404c09d4003029640040ad700002d00 (by decide +kernel)

private theorem row1047528 : Complete 1047528 :=
  complete_of_check 1047528 34
    0xfffe045dfff83e03ffe1ae07ff88782ffe2c603ff8d4807fe3d03fff01947ffc0c70fff05f91ffc0b34bff05dd0ffc0ac41ff02952fdc2aa03f70cf407dc3bb0b7712340ddc4eb4177139107cc3b40173137504cc4c141f20eb405c84d6413212e907c03a600f0102005c04cf4070132104c04b3403012b100404a540001279 (by decide +kernel)

private theorem row262120 : Complete 262120 :=
  complete_of_check 262120 20
    0xfffe82db7ffa41a9ffe930b5ffa79a97fea10a1ffa8b207fe1b4417f889105de10401771d3d05ccc7a413335bd05c8c73413235a105c0f5300703eb804c1017003041660040f9c80003bb6 (by decide +kernel)

private theorem row524264 : Complete 524264 :=
  complete_of_check 524264 22
    0xfffe63137ff9b809ffe75e07ff867d0ffe1a641ff86b50dfe216417f88750dde0da017783a00ddc74141771d2105cc92c0133283005c89250132281405c091e0070260004c09fe003029f00040af300002d54 (by decide +kernel)

private theorem row1048552 : Complete 1048552 :=
  complete_of_check 1048552 26
    0xfffe029dfff84503ffe1ca07ff88cc2ffe2e203ff8da907fe3634b7f8d710dfe355417f8d392dde094037782a405de0b70b770d1d0ddc34041770ce505cc33241330c5905c832b41320c3d05c032440700c7504c030840300c0500402fa40000bcd (by decide +kernel)

public theorem class1000 : ∀ b ∈ extensions 10 10 1000, Complete b := by
  have known : extensions 10 10 1000 = [1000,17384,50152,181224,115688,246760,185320,250856,187368,252904,261096,523240,1047528,262120,524264,1048552] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1000
  · exact row17384
  · exact row50152
  · exact row181224
  · exact row115688
  · exact row246760
  · exact row185320
  · exact row250856
  · exact row187368
  · exact row252904
  · exact row261096
  · exact row523240
  · exact row1047528
  · exact row262120
  · exact row524264
  · exact row1048552

private theorem row1016 : Complete 1016 :=
  complete_of_check 1016 19
    0x3fffa0d2dffe937b5ffa8ced6feab1b5bbac6ad6ed15bf5ba3939d6e0d8374b8344dd260c4f74881c05d6c10cff4b0425fd24107bf48041d3d000e8db000375e8000dc980001e82 (by decide +kernel)

private theorem row17400 : Complete 17400 :=
  complete_of_check 17400 21
    0x3fffa0eedffe93eb5ffa8ead6feab8b5bbac86d6ed162f5ba448fd6e10d6f4b8427bd261082f5b04377d2c10a5f0b042b3d241089f0904243c040cf0a01033a60040895b00035828000d5980001f2a (by decide +kernel)

private theorem row50168 : Complete 50168 :=
  complete_of_check 50168 19
    0x3fffa10adffe945b5ffa906d6feabfb5bbaca2d6ed169f5ba44abd6e10e4f4b842cfd6c10ebf4b042ebc2c10c1e0b0432380c0cd4803026ee8040ce28010236e8000d528000200a (by decide +kernel)

private theorem row181240 : Complete 181240 :=
  complete_of_check 181240 20
    0xfffe849b7ffa532d7fea48b5bfab1ad6eeb2fb5bb45c3d6e9131f5b843cbd6c10f9e5b0439e86c10b6a0b042f684c0cbf8130440380c0cc680303f6e8040ccd80103c5e8000d4b80003852 (by decide +kernel)

private theorem row185336 : Complete 185336 :=
  complete_of_check 185336 28
    0xfffe850b7ffa54e9ffe976b5ffa93e97fea72b5bfab3696feae9b5bbacda96eeb4bb5bb45df96ed185f5ba44e396e913fe5b2432e86c9093a132325604c9146e5b0436686c10a1a0b042a284c0ca38130441f80c0caa80303fc28040cb180103cb28000d2f800038a6 (by decide +kernel)

private theorem row187384 : Complete 187384 :=
  complete_of_check 187384 31
    0x3fffa15edffe95aa7ffa5f6d7fea56a5ffa9e687fea95b5bfab5296feaf0a1bfac16d6eeb3da5bbad4a86eeb60b5bb45fb96ed18ce1bb464f86cd070a1332dbe04cd15161b241de84c8be68132453786c1085a0b0423284c0bf48130443b80c0bfb803040168040c0980103d068000c6b800038fa (by decide +kernel)

private theorem row188408 : Complete 188408 :=
  complete_of_check 188408 28
    0xfffe85eb7ffa5869ffe984b5ffa97697fea80a1ffaa72d6feadba5bfabde86feb0ca13f9bf6d6eeb44a5bbad6686eeb67a13b993a84ce008813384c684cc59c8133466b84c86598132455384c06678130445780c066e80304032804067c80103d22800071d80003916 (by decide +kernel)

private theorem row196600 : Complete 196600 :=
  complete_of_check 196600 19
    0x3fffa196dffe968a7ffa62ed7fea64a5ffaa1e87feaa3b5bfab8a96feafea1bfac4e84fe77b813f90a904de1200133849c04cce9c41323a5504c111cc030404e0040f4f80003932 (by decide +kernel)

private theorem row262136 : Complete 262136 :=
  complete_of_check 262136 18
    0xfffe86cb7ffa5be9ffe992b5ffa9ae97fea8ea1ffaaaa07fe2cc417f8d6104fe3d64177842c04de1120133846404ccde64132377d04c101e0030419e0040faa80003bee (by decide +kernel)

private theorem row524280 : Complete 524280 :=
  complete_of_check 524280 19
    0x3fff98fcdffe6ee27ff9db01ffe2b743ff8af907fe2c5437f8d2905fe351413f8f3d0dde0e1017783bc04de0f6013383f404cca280132288404c0a1a00302a600040b0800002d8c (by decide +kernel)

private theorem row1048568 : Complete 1048568 :=
  complete_of_check 1048568 22
    0xfffe01bdfff84883ffe1d807ff89112ffe23d43ff88d907fe22f4b7f88a10dfe221417f886904fe2134b77826c0dde0b0017782f804de0c50133833004cc20c4132081504c01fe403007dd00401f0400007a5 (by decide +kernel)

public theorem class1016 : ∀ b ∈ extensions 10 10 1016, Complete b := by
  have known : extensions 10 10 1016 = [1016,17400,50168,181240,185336,187384,188408,196600,262136,524280,1048568] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1016
  · exact row17400
  · exact row50168
  · exact row181240
  · exact row185336
  · exact row187384
  · exact row188408
  · exact row196600
  · exact row262136
  · exact row524280
  · exact row1048568

private theorem row12 : Complete 12 :=
  complete_of_check 12 28
    0xfffe6573eff9994fffc65e3eff19b0fbf46733edd1a04fbf067a3edc1a20fb3068f3ef81a58fb6069d3ec81a90fa206ab3c881a7dd22068a7ef01ac8fb406b93ec01b00fa006c73c801b38d2006d53e001b70f0006e334001ba8e0006f130001be080006ff000001f6 (by decide +kernel)

private theorem row524300 : Complete 524300 :=
  complete_of_check 524300 25
    0x3fffadbafbff19cbfff4541fbfd1117efd4020fb74f443efc33f9fb70c3a7ecc1b41fbe09e13ed82404fb206c97e881b09f2206bb7ef012fafb404dabec01386fa004e8bc801380f80048c3c001214e00047e1800592c20018de80005372 (by decide +kernel)

private theorem row786444 : Complete 786444 :=
  complete_of_check 786444 24
    0xfffeb75beffc68efffce99feff4461fbf500f3edd3d2cfbf0d057edc3105fb306e57ef827a0fb609083ec81b79fa206d77ef01172fb40478bec0121afa0048dbe00125278016619a005964280183d98005948200189880005cbe (by decide +kernel)

private theorem row851980 : Complete 851980 :=
  complete_of_check 851980 27
    0x3fffadf2fbff1aabfff378ffbfd01f7efd418cfb74fa63efc3431fb70c487ecc1bcdfbe0a6d3ed825c4fb206ec7ef011567bc1630bed011c67b41645bec011fe7b0164c9e40594e69016ae8a406086780165a9a005af2280183698005ab4200189180005cda (by decide +kernel)

private theorem row868364 : Complete 868364 :=
  complete_of_check 868364 25
    0x3fffae0efbff1b1bfff35b3fbfd0187efd4154fb74f983efc4170fb70f9f3ef82998fb6096a3ef0113a7bc16299af05a12fb4046a9ed058fa6b416929a505a82294180c9a405a9e290181a9a005ad6280182f98005a98200188a80005d12 (by decide +kernel)

private theorem row901132 : Complete 901132 :=
  complete_of_check 901132 17
    0x3fffae2afbff1b8bfff31dffbfcf547efd3ebdfbf0fb67ef82b90fbc04409ef0586e6bc16768af05f6e29c17f08a505ffa29018138a0060a2200187c80005e0e (by decide +kernel)

private theorem row860172 : Complete 860172 :=
  complete_of_check 860172 36
    0xfffeb919fff9e8bfbff1bf9eff9e53fffca225fff0803fbfca1b5eff07e7fbf4a995efd07cbfb74b095edd07affbf0aa05efc052bfb70b105edc04f3fb306fa5ecc01e37bd14faded453b37b114d7de445cab6911731ca445ce37bc183f9ed0626a7b018e09e40625c69018900a406366780183c1a0060d428019119800608020018d4c0005cf6 (by decide +kernel)

private theorem row876556 : Complete 876556 :=
  complete_of_check 876556 37
    0x3fffae627ffe7ccfeffc71a7bfe7beffff28197ffc30afeff27fd7bfc303fefd29f57bf42fcfedd2bd17b742f5fefc2a117bf025bfedc2bed7b7024ddef454936bd156aded4545b6b5155cda545d6f2951769da445cff2911746def060e26bc18319ed0624e6b4188c9a50621629418709a40622429018d29a0060b8280190a9800606420018cdc0005d2e (by decide +kernel)

private theorem row909324 : Complete 909324 :=
  complete_of_check 909324 27
    0x3fffae7e7ffe7dafeffc7367bfe7d3ffff24997ffc326feff247d7bfc31ffefd26057bf4318fefc26217bf0277def454e76bd1578caf4561b29d177b8a545dc3291174ddef0608e6bc181c8af0603a29c18078a50618a29018c48a00640e20018c6c0005e2a (by decide +kernel)

private theorem row878604 : Complete 878604 :=
  complete_of_check 878604 37
    0x3fffae9a7ffe804feffc7527bfe7f6daffa12bfffc9f85fff0e23fbfc9f15eff0e076bfc3f1fefd29d97bf437adafd0fabfb74aed5edd0dcf6b743e3daf5574f6b555ccda555e7a29557979af4568b6b5159bda545ea329517b6da445dfb2911785daf060aa6b4187e9a5061de29418699a4061ec29018cb9a00609c28018fed800604820018bfc0005d4a (by decide +kernel)

private theorem row911372 : Complete 911372 :=
  complete_of_check 911372 30
    0xfffebad9fffa04bfbff1db9effa02f6bfe851ffff24617ffc39dfeff24457bfc396daff0ffffbf497a5efd0e3f6bf43f8daf5576b2bd55e1ca755d4629557909af456a72bd15b0ca745dd229517c18a445e336bc18158af0600229c17f98a50616e29018bd8a0063f220018b8c0005e46 (by decide +kernel)

private theorem row915468 : Complete 915468 :=
  complete_of_check 915468 28
    0xfffebb49fffa083fbff1e29effa0676bfe858caffa17ffffc8b65fff0eaffbfc8af5eff0e936bfc406caff10372bdd5efca775cf22bd55e8ca755d2a29557898af456df29d176d8a545eea2911793caf05fca29c17eb8a50615229018b68a0063d620018b1c0005e62 (by decide +kernel)

private theorem row1046540 : Complete 1046540 :=
  complete_of_check 1046540 28
    0xfffe730dfffa09f3ffe82ecbffa1b72bfe866ffff1cdf7ffc3b2cfff0f032ffc41bcaff10532fdd604caf757f72ddd72e8a775cd62bd55f6ca755d0e29557828af456fb29d175f8a545eb2291179acaf05f7629c17d68a50611a29018a88a0063ba20018aac0005f2b (by decide +kernel)

private theorem row916492 : Complete 916492 :=
  complete_of_check 916492 20
    0xfffebbb9fffaf0afbff1e99effb8cb6bfeed3caffbb8729feb488a7790c029dd60b0a75599829556c10a745d9a29517b38a445f3e29c17e48a50613629018af8a0063a720018a3c0005e7e (by decide +kernel)

private theorem row1047564 : Complete 1047564 :=
  complete_of_check 1047564 22
    0xfffe729dfffaf263ffebd08bffaf5e2bfeeefcb7fadae29feb5d8b7784d429de2460b77539429dd50f0a75555429555940a745d6229517a58a445f2229c17620a505ebc29018a18a00639e200189cc0005f0f (by decide +kernel)

public theorem class12 : ∀ b ∈ extensions 10 10 12, Complete b := by
  have known : extensions 10 10 12 = [12,524300,786444,851980,868364,901132,860172,876556,909324,878604,911372,915468,1046540,916492,1047564] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row12
  · exact row524300
  · exact row786444
  · exact row851980
  · exact row868364
  · exact row901132
  · exact row860172
  · exact row876556
  · exact row909324
  · exact row878604
  · exact row911372
  · exact row915468
  · exact row1046540
  · exact row916492
  · exact row1047564

end LeapsInBounds.Proofs.AffineGeneralSeven
