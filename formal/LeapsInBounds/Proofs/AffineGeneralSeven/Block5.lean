module

public import LeapsInBounds.Proofs.AffineGeneralSeven.Witness
import Mathlib.Tactic

/-! # Relabeling certificates for six-line prefixes

Each entry records the fifteen new signs, the index of a representative
and the signed permutation carrying it to the full word. Lean checks
all relabelings as well as equality with the admissible suffix spectrum. -/

namespace LeapsInBounds.Proofs.AffineGeneralSeven

private theorem row19 : Complete 19 :=
  complete_of_check 19 31
    0x3fff892cffbe2523fcf8980fe3e27c3fee8964ff3a2673f8e8a0cff3226e3ecc89d4fe3228a3e8c8a44fe222983e888a98f2222ad34888ad0fe2029f3e880609f2201747488057dfe002bb3e800b08f2002c934800b40fc002d73e000b78f0002e534000bb0e00023a70000745800011b4000008a (by decide +kernel)

private theorem row524307 : Complete 524307 :=
  complete_of_check 524307 27
    0x3fffad71ffbeafa7fcfaa0dfe3e9877feeac05ff3aa8a7f8ea639ff32a917ecca84dfe329957e8ca4cdfe2276b3e889d74f2227563f880ad9fa2019e7c880641fe00241be8008c8f20022b3f00075cf8001c93c000708e0001bb18001d9520006e7400018e1 (by decide +kernel)

private theorem row786451 : Complete 786451 :=
  complete_of_check 786451 26
    0xfffeef4ffefbe8fff3f060ff8fbed5ffbafbfffcec1bbfe3afbc7fccb5f4fb32d763f8cb220fa32c813f889dc8fa227643f880b49fa201ba7f800762fa002393f00077e7c00ea5fe0007407800dee5a0035dd2800d07580032092000c4340002f4d (by decide +kernel)

private theorem row917523 : Complete 917523 :=
  complete_of_check 917523 19
    0x3fffa1afffbe96effcfa9abfe3eae8ffeea647ff3aa8dff8eac13ff32aa9ff8cac67fe227793f8810b3fe00122bf0004a67c00e9ecf003a5f2c0111a4a0040372000f49c000391b (by decide +kernel)

private theorem row1043 : Complete 1043 :=
  complete_of_check 1043 39
    0x3fff90d4ffbe43c3fcf9128fe3e4663f0f903dffba4433fce9144fe3a46d3f0e9059ff324583ecc917cfe324743e8c91ecfc3241d7e0c8f09fe224823e889224f2224903488925cfc224247e088f25f02234474088ac5fc020893e008240f00209734008588e00209e300085c080020ce400081b1fc0042b7e000f5df00035974000b35e000225700006d580000ff400000fa (by decide +kernel)

private theorem row525331 : Complete 525331 :=
  complete_of_check 525331 35
    0x3fffad1dffbeade7fcfa981fe3e9647f0fa185ffbaae57fcea99dfe3a96b7f0ea1a1ff32a6e7ecca7a5fe329727e8ca425fc3286f7e0ca0c1fe226ed3e889b7cf2226d83f0898f8f8226303c0898a4fc020193e00809cf00202e380080d460025c208009a3400025f27f000484f8001133c000430e00010518001d4120006d24000188d (by decide +kernel)

private theorem row787475 : Complete 787475 :=
  complete_of_check 787475 37
    0x3fffbb9bffbef95ffcfc14bfe3ef927f0fbb8dffbafb8ffcec175fe3afa07f0ebbc5ff32d0d3eccb418fe32c493e8cb108fc32bd93e0caf48fe226f43e889b98fc226453e0898dcfc020121f009698f8020201e0096b468025b40a0099e060025bb08009a1800027273f0004a07c00e9d7e0004687800de75a0035c12800d00580031ed2000c3c40002f31 (by decide +kernel)

private theorem row918547 : Complete 918547 :=
  complete_of_check 918547 28
    0xfffe864ffefa59fff3ea63ff8fab87fc3eb4affeea62bff3aa86ff8eabf7fc3ab5fffccaa8bfe32b12ff0cadb7fe226fb3f089930fc0200b1f00967c3c0265c0b0099a82802671080099fc00027203f0004c27c01199cf0045492c011134a00401b2000f42c00038ff (by decide +kernel)

private theorem row795667 : Complete 795667 :=
  complete_of_check 795667 37
    0x3fffbb63ffbef87ffcfc12ffe3ef8b7f0fbb717c3ee7a7feebec7ff3b0567f8ebe65fc3aeea5f0eba05ff330647eccc041fe32fa77e8cbd31fc32ef85f0cba21f832e495e0cb7497c12e8f5e04b7656812d624a04b3c97c02b791e00ae006802b870a00b0146002b8e0800b04c0002bbe5f003a597800de05a0035a52800cf9580031d12000c3540002f15 (by decide +kernel)

private theorem row926739 : Complete 926739 :=
  complete_of_check 926739 31
    0x3fffa177ffbe960ffcfa973fe3eadaff0fad0f7c3f17c7feea60fff3aa7fff8eabdbfc3ab58df0ec629ff32a9bff8cac2ffc32b66df0cc6457c130730f04c1e82c130880a04c23c7c02b720f00afa42c02bf70a00aff82002c0c0000b1b87c01153cf0045332c0110c4a003fff2000f3bc00038e3 (by decide +kernel)

private theorem row861203 : Complete 861203 :=
  complete_of_check 861203 44
    0xfffee37dfffc7baffbef3adfefc86fff3effedfcfc8377d3f2b99f0fce09ffbaf56dfeec6e7ff3b01adfcec6cb7d3b3069f0ece25ff33021dfccc6affb331191eccc6937d3335a9e4cce667c333905e0ccd457d133539e44ce4a691338b8a44ce127c133975e04cd6168133044a04cadd7c031a71e00c6b868031b50a00c84060031bc0800c87800031ec5f00446f780101bda0040532800ff8d8003d432000f34c00038c7 (by decide +kernel)

private theorem row992275 : Complete 992275 :=
  complete_of_check 992275 38
    0xfffe81edfffc79effbe8f7dfefc8a7ff3e9d7dfcfc88b7d3f2b29f0fcf9affba921dfeec73bff3aa01dfcec71f7d3b2ff9f0ed0b2ff32a1ddfccc7037d3334c9f0cd1ca7d133458f44ccfa2d133378a44cdf67c1346b8f04d1922c1345d8a04d2567c031a00f00c7d02c032020a00c82420032170000c9587c01114cf0044372c014b88a003fc72000f2dc00038ab (by decide +kernel)

private theorem row930835 : Complete 930835 :=
  complete_of_check 930835 28
    0xfffe856ffefa567ff3ea55ff8fab4ffc3eb3cdf0fc5d53c3f1367feea5f3ff3aa78ff8eabbffc3ab51df0ec60d3c3b13d4f06c3382c1b0dc0f04c2582c130a40a04c2ac3c02c980b00b2982802cad0800b2d00002d320f0045172c011054a003fab2000f26c000388f (by decide +kernel)

private theorem row996371 : Complete 996371 :=
  complete_of_check 996371 38
    0xfffe810dfffc782ffbe8e9dfefc8eeff3e9c9dfcfc8c37d3f2ab8f4fca5a7c3f3df8f0fcf46ffba913dfeec773ff3a9f3dfcec7577d3b2f88f4ecbc67c3b4258f0ed07a3d1b2ea8b46cb8e3c1b4178b06d0423d133308b44cca629133768f04d15a2c1344f8a04d23a3c0325d0b00c9ac28032720800c9e400032d40f00441b2c014b18a003f8f2000f1fc0003873 (by decide +kernel)

private theorem row1029139 : Complete 1029139 :=
  complete_of_check 1029139 37
    0x3fff9f637fff1d28fffc6f6ffbe8a3dfefc8b63fbf21f8f6fc8623d3f27a8f0fced6ffba8b1dfeec78f3fbb1eacf6ec95e3d3b2d58f0ed00a3d9b2508b66c9263d1b2ce8b46cb1e3c1b3fb8b06cfd23d1331b8b44cc5229133688f04d1062c1343a8a04d2023c0339f0b00ce9828033ad0800ced000034010f0043ff2c014aa8a003f732000f18c0003857 (by decide +kernel)

private theorem row932883 : Complete 932883 :=
  complete_of_check 932883 20
    0xfffe84fffefa54bff3ea4eff8fab33fc3eb35df0fc5b93c3f12f4b0fc3c12c1f0f80b06c3a82c130b90a04c3002c02cc20a00b3242002cd00000b5382c010fe4a003f572000f11c000383b (by decide +kernel)

private theorem row998419 : Complete 998419 :=
  complete_of_check 998419 28
    0xfffe7fbdfffc766ffbe8d4dfefc8d2ff3e9b4dfcfca927d3f29d8f4fca3e2d3f2889f0fcf623c3f3ca8b0fcf0e2d1f2818b07cef22d1b2dc8b06d0262d133228a44cdbe2c134488a04d21e2c032870a00ca3820032950000cbc02c014a5ca003f3b2000f0ac000381f (by decide +kernel)

private theorem row1031187 : Complete 1031187 :=
  complete_of_check 1031187 30
    0xfffe7c3dfffc72e3fff1b6bfefa23b7fbf2268fefc8463dbf20a8b6fc80e3d3f2738b4fc9b23c3f3ae8b0fce9e2d9f1fc8b47c9962c1f27d0b66c90a2d1b2c08b06cfb62d1330d8a44cd862c134338a04d1e62c033c20a00cf2420033d00000d0742c014a38a003f1f2000f03c0003803 (by decide +kernel)

private theorem row1047571 : Complete 1047571 :=
  complete_of_check 1047571 27
    0x3fff9e677fff1c48fffc6be2fff1a88b7fc6862dbf1f58b4fc97a2c3f3a08b7799802d9ebed0b47b2702c1ecb80b66c1f82d1b09a0b06c2bc2d130d20a44c47c2c130e00a04c4982c030ee0a00c4b420031340000c4ec2c0149c8a003f032000efcc00037e7 (by decide +kernel)

public theorem class19 : ∀ b ∈ extensions 10 10 19, Complete b := by
  have known : extensions 10 10 19 = [19,524307,786451,917523,1043,525331,787475,918547,795667,926739,861203,992275,930835,996371,1029139,932883,998419,1031187,1047571] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row19
  · exact row524307
  · exact row786451
  · exact row917523
  · exact row1043
  · exact row525331
  · exact row787475
  · exact row918547
  · exact row795667
  · exact row926739
  · exact row861203
  · exact row992275
  · exact row930835
  · exact row996371
  · exact row1029139
  · exact row932883
  · exact row998419
  · exact row1031187
  · exact row1047571

private theorem row531 : Complete 531 :=
  complete_of_check 531 28
    0xffff5143fefd46cff3f5293f8fd4f8ffbb5223fced4c0fe3b5453fccd4dcfe3354c3f88d54cde235477588d4c9d2235087f880a4dde20285758809a5d2201587f801db2de00996f5802a4bd200aaeff001dcedc00c89b50035fad000df5b00037af8000de4c00016be (by decide +kernel)

private theorem row131603 : Complete 131603 :=
  complete_of_check 131603 27
    0x3fffdcc2ffbf88f7fcfe0d1fe3f81f7feedabfff3b6bdff8edab1ff336587f8cd945fe2364a7788d90dd62362e7f8811f5de2046f7588114dfe006eeb78025cfd600a6fff001bd6dc00c4aa7003ea3d400d0ea5004197840101c810046c28000dddc0002e0a (by decide +kernel)

private theorem row393747 : Complete 393747 :=
  complete_of_check 393747 22
    0xffff602ffefd8f6ff3f628bf8fd86affbb541bfced4b2fe3b51ebfccd40afe334f4bf88d37ede23607ff881097de2041eff8018fede00870ff00191adc00bdaa7003be71c00e89c3004e470401355c000375b (by decide +kernel)

private theorem row918035 : Complete 918035 :=
  complete_of_check 918035 20
    0xfffe419ffef91a6ff3e44dbf8f90feffba27fbfce898efe3a255bfcc854afe32144bf888202fe20087bf80005efc000109f0016923c00b7787003a432c011a583004e63040134ec000373f (by decide +kernel)

private theorem row1555 : Complete 1555 :=
  complete_of_check 1555 34
    0xffff6103fefd85cff3f6253f8fd8e8fc3f5f17feed878ff3b62c3f8ed904fc3b5ff7fccd8ccfe336483f0cd819fe2364f3788d958d62365d3488d990fc234e13708d3d8d4235043408d42cfc0208237008518d4021543400856cc0021692000882800025fcbf001deadc00b14b5002a92d000aabb00028b68000a268000172e (by decide +kernel)

private theorem row132627 : Complete 132627 :=
  complete_of_check 132627 36
    0xffff737bfefe36bff3f912ff8fe35dfc3f73b3feee08bff3b837ff8ee24bfc3b7343fcce0fbfe33899ff0cdcb4fe238dff788e261d62383d7f08d368dc234ef3508d3f4fc0207b370084fc9c021ee3500853494021f5210087f004027972000880c00027a53f001bf2dc00b0da7002c1ad400a9da5002a5a8400a18810047168000a1f80002e5e (by decide +kernel)

private theorem row394771 : Complete 394771 :=
  complete_of_check 394771 30
    0xffff5f4ffefd8daff3f621bf8fd84efc3f60cbfeed4eaff3b525bf8ed45efc3b510bfccd3eefe334edbf0cd39afe234d8b788dcaefc234d33708d3a0fc02074370084e09c021e707009e080c0278901009e40000279e3f001936dc00b68a7002d861c01192c30051b70401347c0003723 (by decide +kernel)

private theorem row919059 : Complete 919059 :=
  complete_of_check 919059 30
    0xfffe412ffef918aff3e446bf8f90e2fc3e431bfee89e2ff3a25cbf8e893afc3a247bfcc852efe3213dbf0c84dafe22079bf0881cafc020041f0096603c0265507009c102c0266303009c2c040271200009c64fc000099f0016763c00b70870041c62c0119e8300519b0401340c0003707 (by decide +kernel)

private theorem row927251 : Complete 927251 :=
  complete_of_check 927251 32
    0xfffe40bffef9312ff3e4a8bf8f9286fc3e49a9f0fa1d6ffba319bfce8bf6fe3a2f6bf0e8bbe7c3a7aabfcc87cefe321ecbf0c87967c327809f049c0a3c12c508b04c2047c026538f00af881c02c520b00afc00c02c590100b1800002c671f00196a3c00be7870041e22c011f28300517f0401339c00036eb (by decide +kernel)

private theorem row992787 : Complete 992787 :=
  complete_of_check 992787 38
    0xfffe3a9dfffa2b6ffbe4cb9fefa27eff3e4af9fcfa22a7d3e8839f0fa1f2ffba3209fee9f52ff3a3049fce9efe7d3a7b89f0e9ec6ff321fa9fcc9e567d3278e9f0c9e1e7d127108f44b17a2d132469f049c263c12c578b04c8fe7c026618f00afba1c0307f8b00c7ec0c032410100c920000324f1f0019a23c00bf58700421a2c01200830051630401332c00036cf (by decide +kernel)

private theorem row931347 : Complete 931347 :=
  complete_of_check 931347 29
    0x3fff9013ffbe511bfcf93f2fe3e4f5bf0f93ba7c3e8bb8f0fbbfaffba390bfce8deefe3a374bf0e8db67c3a7e28f0eb7ee3c1ad848b06c3543c12d148b04c2743c02c910700b4582c02c9f0300b4740402d240000b4ac3c00c96870042522c0125b83005147040132bc00036b3 (by decide +kernel)

private theorem row996883 : Complete 996883 :=
  complete_of_check 996883 38
    0xfffe39bdfffa43effbe51cdfefa396ff3e5039fcfa3427d3e8c98f4fbc327c3e8c28f0fbc16ffba3979feea032ff3a3829fce9fde7d3a7f08f4eb8267c3a7e98f0eb80a3d1ad928b46cc463c1ad8b8b06cc2a3d12d228b44cb123c12d1b8b04caf63c02c9d8700c26e2c032640300cafc04032c60000cb343c00ca48700428a2c012698300512b0401324c0003697 (by decide +kernel)

private theorem row1029651 : Complete 1029651 :=
  complete_of_check 1029651 37
    0x3fff8c937ffe91d8fffbd4affbe4cfdfefa3ce3fbef368f6fbcbe3d3ef218f0fbc6affba3a59feea06a3fbae338f6eb8b23d3ae1e8f0eb85e3d9adb58b66ccd23d1ada78b46cc9a3c1ada08b06cc7e3d12d3e8b44cb823c12d378b04cb663c02cb98700c2c22c0327e8300cfb004033f30000cfe83c00cc0870042de2c012858300510f040131dc000367b (by decide +kernel)

private theorem row933395 : Complete 933395 :=
  complete_of_check 933395 19
    0x3fff8fdbffbe53fffcf955efe3e550bf0f95267c3e99b8f0fbf0a2c3f49acb07c3c42c1b0e30b04c2c82c02cbb0300b4e40402d400000b51c2c0139d830050f30401316c000365f (by decide +kernel)

private theorem row998931 : Complete 998931 :=
  complete_of_check 998931 26
    0xfffe386dfffa7beffbe507dfefa716ff3e562dfcfa6c27d3e9a98f4fbf422d3f4a79f0fa68a3c3efc98b0fd2872d1f3a30b07cefc2d1b4378b06d0c22d133f18b04cfaa2c032800300cb6c04032e20000cba42c013a4830050d7040130fc0003643 (by decide +kernel)

private theorem row1031699 : Complete 1031699 :=
  complete_of_check 1031699 28
    0xfffe308dfffa7f63fff016bfef92cf7fbe9d38fefbfea3dbeff38b6fd2db3d3efe58b4fd2bf3c3efde8b0fd2a32d9f1ff0b47c9a02c1f2840b66d16a2d1b44c8b06d1162d1340d8b04d01a2c033bb0300d020040340f0000d0582c013c0830050bb0401308c0003627 (by decide +kernel)

private theorem row1048083 : Complete 1048083 :=
  complete_of_check 1048083 25
    0x3fff87fb7ffea198fffc0762fff11d4b7fc4592dbf10f4b4fc4212c3f1014b77999c2d9ebf40b47b28c2c1ecbf0b66c2142d1b0a10b06c2d82d130d90b04c39c2c030fa4300c3b104030de4000c3412c010f34300439504010d74000360b (by decide +kernel)

public theorem class531 : ∀ b ∈ extensions 10 10 531, Complete b := by
  have known : extensions 10 10 531 = [531,131603,393747,918035,1555,132627,394771,919059,927251,992787,931347,996883,1029651,933395,998931,1031699,1048083] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row531
  · exact row131603
  · exact row393747
  · exact row918035
  · exact row1555
  · exact row132627
  · exact row394771
  · exact row919059
  · exact row927251
  · exact row992787
  · exact row931347
  · exact row996883
  · exact row1029651
  · exact row933395
  · exact row998931
  · exact row1031699
  · exact row1048083

private theorem row595 : Complete 595 :=
  complete_of_check 595 26
    0xffff55a3fefd584ff3f56f3f8fd5f4de3f58b3feed5a0ff3b5763f8ed610de3b592378ad5fdd62b5717788d501d62352b7488d405de2027e75880989d2201517780263fd600a8bf4802a9fdc00fbdf50041b3d000d7bf00035d38000d6dc00016da (by decide +kernel)

private theorem row131667 : Complete 131667 :=
  complete_of_check 131667 25
    0x3fffdcfaffbf8887fcfe0b5fe3f818778fe029ffbb6a8ffcedadbfe3b6a5778eda79de2b690758ada09de2363c7588d89dde2046875881131de0096cf58029a3dc00fa1e7003e6bd40105ee500415f8401015810046de8000d66c0002e26 (by decide +kernel)

private theorem row393811 : Complete 393811 :=
  complete_of_check 393811 19
    0x3fffd7efffbf691bfcfda0efe3f675b78fdf6affbb580bfced5cafe3b564b78ed707de2b5f9f788d803de20417f78021a7dc00ef2e7003baf1c00e82c3004e2b0401301c000357f (by decide +kernel)

private theorem row1619 : Complete 1619 :=
  complete_of_check 1619 35
    0x3fffd9acffbf6723fcfda00fe3f68e378fda70fc3f5ea770fd6e5ffbb6793fceda1cfe3b695378eda8cfc3b5f8770ed701de2b6aa358adae0dc2b566350ad5d0de236b13588dafcd22365a7708d480d42352e3408d4d4dc0225735008994d00226c300089cc80023140000980edc00affb5002a22d000a8fb00028468000a0a8000174a (by decide +kernel)

private theorem row132691 : Complete 132691 :=
  complete_of_check 132691 37
    0x3fffdd16ffbf8d3ffcfe42ffe3f8d0778fe1b9fc3f749370fddb0ffbb81bffcee0c3fe3b88bf78ee213fc3b742370edd78de2b88a758ae0bddc2b55f350ad5b4de238917588e0d9dc235193508d49cdc0225027008be0d40225e25008bfc840230601009f04800230d00009f3cdc00af8a7002bc6d400a81a50029ea84009fc810047328000a0380002e7a (by decide +kernel)

private theorem row394835 : Complete 394835 :=
  complete_of_check 394835 29
    0x3fffd7b7ffbf68abfcfd9f2fe3f66eb78fdf4efc3f667b70fdd94ffbb579bfced5aefe3b55db78edd72fc3b556b70edd5cde2b740b70ad560de23732b708d448dc0224927008bc41c027ac03009ecc04027ba00009f20dc00b5aa7002d4e1c0118bc300509f04012fac0003563 (by decide +kernel)

private theorem row136787 : Complete 136787 :=
  complete_of_check 136787 37
    0x3fffdd32ffbf8c5ffcfe413fe3f8c9778fe19dfc3f788370fdee49c3f7957feee053ff3b829ff8ee1f7de3b876ff0ede04dc3b7ab270ede71de2b87c758ae0a1dc2b59e270ad73cd42b5a5250ad7589c0a3e625028fb4840a3f40102a1349c0237625008df4840238401009fe4800238b0000a01c9c00aeaa50029ce84009ee8100476a80009f580002eb2 (by decide +kernel)

private theorem row398931 : Complete 398931 :=
  complete_of_check 398931 32
    0xffff5e6ffefdb5eff3f6d0bf8fdb26de3f843bf0fdb0adc3f7b2270fdf38ffbb5aabfced68efe3b59cb78edea6fc3b595b70ede909c3b7c7378addfedc2b597270ad7209c0a3df0702a0e00c0a83f0102a1189c0236f07009f900c027eb01009fc8000280027002d321c01184c300508304012f3c0003547 (by decide +kernel)

private theorem row407123 : Complete 407123 :=
  complete_of_check 407123 30
    0xffff5dfffefdbfbff3f6f3bf8fdbb2de3f8a5bf0fdb96dc3f89ea70fdc5f1c3e582ffeed76eff3b5d4bf8ed736de3b79dff0ed71adc3b7c5a70edc971c3a590c706ac710c1ab234702bab00c0aeb30102bae81c02dfd0300b8100402e0b0000b8481c0113ec300506704012ecc000352b (by decide +kernel)

private theorem row931411 : Complete 931411 :=
  complete_of_check 931411 30
    0xfffe3fdffef951bff3e534bf8f94b6fc3e5269f0fa4e63c3ef59870faad3ffba3f9bfce8faefe3a3e4bf0e8f767c3a8368f0ebaaa1c3ab1dcf06b93e1c1b15a0b06c4880c1b1610702b9440c0ae580102b97c1c02d860300b6340402d940000b66c1c010cc8300504b04012e5c000350f (by decide +kernel)

private theorem row996947 : Complete 996947 :=
  complete_of_check 996947 37
    0x3fff8e537ffe978bfef94577fbe955bfcf94ee7f3e94e9f4fa51e3d3ef679f0fa5023c3ef60870faaefffba4009feea14aff3a3f29fcea12e7d3a8448f4ebae27c3a83d8f0ebac61c3ab24cf46b9762d1b3658f06b95a1c1b15f8b06cd7a0c1b4c50702c4820c0b3600102cd9c1c030d38300cc3004033130000cc681c010da8300502f04012dec00034f3 (by decide +kernel)

private theorem row1029715 : Complete 1029715 :=
  complete_of_check 1029715 36
    0xfffe31ddfffa5fe3ffefadbfef93237fbe95c8fefbe0e3dbef7c8f4fbdd63c3ef6e870fab0bffba4079feea1663fbaed48f6ebb363d3aec68f0ebafe1c3ab2bcf66b9ca2d9b37a8f46b9ae2d1b3738f06b9921c1b1668b06cdb20c1b4ca8702c49e0c0b4780102d1fc1c030e18300d0c804034390000d1001c010e88300501304012d7c00034d7 (by decide +kernel)

private theorem row409171 : Complete 409171 :=
  complete_of_check 409171 20
    0xffff5d8ffefdbdfff3f713ff8fdc22de3f8ebbf0fdc06dc3f8e5e70fdc0b1c3e56dc30f952b0c1eb314306aca90c0aec10102bb200c02e190100b8800002e2703004ff704012d0c00034bb (by decide +kernel)

private theorem row933459 : Complete 933459 :=
  complete_of_check 933459 22
    0xfffe3efffef94e3ff3e57eff8f95cefc3e56c9f0fa8d63c3f025c70fa8db2c3efc3c30fa6732c1f1300307c5bc2c1b1290306c5a00c0ae660102b9b40c02da20100b6a40002db003004fdb04012c9c000349f (by decide +kernel)

private theorem row998995 : Complete 998995 :=
  complete_of_check 998995 28
    0xfffe37fdfffa9d2ffbe500dfefa946ff3e55bdfcfa92a7d3ea438f4fc0ca2d3efdfdf0fa8f23c3f02cc70fa8f72c3efcac30fa68f2d1f3aa0b07cf180c1f3d40b46d1f62c1b4768306d3300c0b36e0102cdd40c033210100cca0000332f03004fbf04012c2c0003483 (by decide +kernel)

private theorem row1031763 : Complete 1031763 :=
  complete_of_check 1031763 30
    0xfffe301dfffa9ee3fff056ffef92b37fbea588fefc11e3dbf041cb6fbfd33d3f03acb4fbf9b3c3f033c70fa9132c3efd1c30fa6ab2d9f2060b47c9bc2c1f28b0307ca642d9b4928b46d22e2c1b4848306d3010c0b4860102d2340c034470100d138000345503004fa304012bbc0003467 (by decide +kernel)

private theorem row1048147 : Complete 1048147 :=
  complete_of_check 1048147 26
    0xfffe1f7dfffaa5e3fff064cbffc0432dff009cb6fc00b2d3efedcb0fbf630c3e9b8cb7799b82d9ebfb0b47b2a82c1ecc60307b3502d9b08c0b46c2a02c1b0bd0306c3250c0b0c24102c2b50c030bb4100c2990003098430042d1040109f4000344b (by decide +kernel)

public theorem class595 : ∀ b ∈ extensions 10 10 595, Complete b := by
  have known : extensions 10 10 595 = [595,131667,393811,1619,132691,394835,136787,398931,407123,931411,996947,1029715,409171,933459,998995,1031763,1048147] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row595
  · exact row131667
  · exact row393811
  · exact row1619
  · exact row132691
  · exact row394835
  · exact row136787
  · exact row398931
  · exact row407123
  · exact row931411
  · exact row996947
  · exact row1029715
  · exact row409171
  · exact row933459
  · exact row998995
  · exact row1031763
  · exact row1048147

private theorem row851 : Complete 851 :=
  complete_of_check 851 29
    0x3fffdd64dfff7673fefdd80dfbf76e37afddd4de3f77c3feed6f9dfbb5b777aed6c1de3b58677aad6a5d6ab5a2778ad5e1d62b56a7788d4e5d6235247488d3e9de202777588096dd22014a77802623d600a84f4802a83dc00fb6f500416ed000d0bf00034138000cfdc00019ea (by decide +kernel)

private theorem row131923 : Complete 131923 :=
  complete_of_check 131923 28
    0xffff75ab7ffdf46ffbf886f7efe1b1debf85e778fe00dffbb6a1f7eeda6bdebb6e0f78eda5ddeab6d675aadb3dde2b689758ad9edde236357588d881de2046175881115de00965f5802987dc00f93e7003e33d401050e500411a8400ff98100484a8000cf6c000301e (by decide +kernel)

private theorem row394067 : Complete 394067 :=
  complete_of_check 394067 21
    0x3fffd70fdfff7d8bfefda7edfbf80bb7afdff6de3f7efbfeed643dfbb589f7aed6cfde3b5baf7aad793de2b5ebf788d7cbde20410f780218bdc00ee4e7003b771c00e7bc3004e0f04012b4c00033bf (by decide +kernel)

private theorem row1875 : Complete 1875 :=
  complete_of_check 1875 36
    0xffff761b7ffdf94ffbf7d737efdfb0debf7fa378fe020dc3f7f13feedf78dfbb7f337aee004de3b80f370edf70deab81635aae0acde2b81d358ae0c8dc2b677350ada14de238243588e0e4d2238403708d870d42362a3408d8c4dc024413500913cd0024563000917480024bf00009acadc00ae3b5002996d000a6cb000279e80009e080001a5a (by decide +kernel)

private theorem row132947 : Complete 132947 :=
  complete_of_check 132947 38
    0xffff768b7ffdf9affbf871f7efe464debf920378fe45cdc3f7ea3feee037dfbb806f7aee187de3b86ff70edf54deab8c3f5aae40bde2b8d1f58ae427dc2b670350ad9f8de238d8f588e443dc236153508d88cdc0243a2700928cd402448250092a884024b10100a23080024b80000a268dc00adca7002b56d400a5ea500295e84009d28100489e80009d980003072 (by decide +kernel)

private theorem row395091 : Complete 395091 :=
  complete_of_check 395091 29
    0x3fffd6f3dfff7edbfefda62dfbf804b7afdfdade3f7e8b70fdf8cffbb587b7eeddebdebb771b78eddaadc3b763b7aadd3ade2b747b70ad9a4de23739b708d838dc02433270092701c028770300a1f804028850000a24cdc00b45a7002cfa1c0117dc3004f8704012adc00033a3 (by decide +kernel)

private theorem row137043 : Complete 137043 :=
  complete_of_check 137043 38
    0xffff76fb7ffdfd2ffbf863f7efe47bdebf92cf78fe494dc3f853270fe2d4ffbb7fff7eedfe3debb85af78ee1a3dc3b845270ee29cdeab8bcf5aae3efde2b8caf58ae3fedc2b6cb270adbb8d42b6d2250adbd49c0a52f250294d8840a53d0102a5409c024f7250093f884025050100a348800250c0000a3809c00acea500294284009c4810048d680009cb800030aa (by decide +kernel)

private theorem row399187 : Complete 399187 :=
  complete_of_check 399187 32
    0xffff5b5f7ffdfeeffbf6e2f7efe17edebf858b78fe146dc3f84c270fe2b8ffbb5b1b7eeddcfdebb7c0f78edededc3b7b0a70ee280deab78db78ade1adc2b6c4270adb9c9c0a5280702a4ec0c0a9420102a5249c024f00700a2f40c028c40100a32c00028d927002cde1c01176c3004f6b04012a6c0003387 (by decide +kernel)

private theorem row169811 : Complete 169811 :=
  complete_of_check 169811 45
    0x3fffddf3dfff802a7ffdfbdffbf808f7efe45f9fbf7e877afe4979ebf851672fe2cd9c3f8f43feedfc7dfbb7eae7eedf8fdebb853e7aee1339cbb8ac670ee3b4deab8b5e7aae2bbd6ab8f4e5aae3aa9cab71f252adc1e9c2b70a250adc449c8a58a252295ca848a54f8122ab289c0a575250295f0840a5568102a9309c025522500956484025600100a6c880025670000a7009c00ac7a500292684009af81004a9680009bd80003382 (by decide +kernel)

private theorem row431955 : Complete 431955 :=
  complete_of_check 431955 39
    0x3fffd62fdfff809a7ffdf69ffbf69cf7efe1b69fbf7d377afe19a9ebf843672fe2959c3f8eb7feed6e2dfbb76ce7eedd97debb7b9e7aedecb9cbb89e670ee398deab794a7aadf3b9cab718270adc0c9c8a5830722aad40c8aabc0122ab0c9c0a56e0702a8dc0c0aa3e0102a9149c0254b0700a6740c029a40100a6ac00029b927002cc21c0116fc3004f4f0401298c000334f (by decide +kernel)

private theorem row407379 : Complete 407379 :=
  complete_of_check 407379 29
    0x3fffd6bbdfff810bfefdb6fdfbf8c1b7afe2eade3f8b3b70fe2b29c3f71ec70f9627ffbb5e2b7eedd43debb78ff78ede5bdc3b7cca70edc591c3a5814706aacd0c1aaba4702bd6c0c0af620102bda41c02f000300bc1c0402f0e0000bc541c01137c3004f330401291c0003333 (by decide +kernel)

private theorem row440147 : Complete 440147 :=
  complete_of_check 440147 39
    0x3fffd5f7dfff817a7ffd9d5ffbf68ef7efe33e9fbf66e77afe3229ebf6c9672fdbb11cbe52d670fdc211c3e5737feed7a6dfbb749e7eed99ddebb788e7aedb099cbb6e5472e94999c3b701470e95b11c9a9394326a5011c1aa354306a8f11c8af594322bd81048af6e4702c0980c0b02d0102c0d01c02fc40300bf2c0402fd20000bf641c01130c3004f17040128ac0003317 (by decide +kernel)

private theorem row505683 : Complete 505683 :=
  complete_of_check 505683 38
    0xffff53ef7ffe07a9fff61a47ff90fdffbf63af7efe35a9fbf61347ef90e11dbe4a1472f93d51c3e5507feed7c2dfbb73be7eed8311fba431476e92691cba4ee470e95251d9a8754366a1f11c9a8bb4326a3091c1a99b4306a6891c8aefe4322bc15048af1a4702bf090c0afc94102bf791c0349b0300d28804034a90000c4061c010f1c3004efb0401283c00032fb (by decide +kernel)

private theorem row1029971 : Complete 1029971 :=
  complete_of_check 1029971 42
    0xfffe27cdfffa61a3ffefb487ffab97ffbe466dfefa58e3fbef9187efab7b3dbef8a876fab5f1cbead0c70fab27ffba40e9feea1823fbaee287eead1f3dbaedb876ead031cbab39c70eaccb3d9ae798766c5ee2d9b3818366cf9d1c9b1748326cf811c1b16d8306cf651c8b1358322cf49048b3b64702c4ba0c0b3cb4102cebd1c030ef8300cf1104033a84000ce851c010f8c3004ef5040127cc00032df (by decide +kernel)

private theorem row409427 : Complete 409427 :=
  complete_of_check 409427 20
    0xffff5a7f7ffe096ffbf6d4f7efe402debf8faf78fe3cfdc3f8ece70fdc271c3e574c30f95470c1eac84306ab050c0af700102bddc0c02f1c0100bc8c0002f2a03004ec30401275c00032c3 (by decide +kernel)

private theorem row442195 : Complete 442195 :=
  complete_of_check 442195 28
    0xffff56ff7ffe0b29fff6837fefda03dfbf908e7efd9f1debf901e7afdb419cbf6f3472f94d10cbe53b670fdc431c3e57bc30f95630c9e94e4307a9290c9a9474306a90d0c8af674122bdd50c0b0324102c0ec0c02fe00100bf9c0002fee03004ea7040126ec00032a7 (by decide +kernel)

private theorem row507731 : Complete 507731 :=
  complete_of_check 507731 30
    0xffff529f7ffe0ce9fff62847ff9135ffbf625f7efe43f9fbf62147ef91191dbe4a8436f92bd1cbe4fc432f940d1c3e557430f957f0d9e88a4327a3410c1e9b04366a20d0c9a8c94306a6a50c8af0c4122bc850c0afd04102bf950c034a74100d2c0000310883004e8b0401267c000328b (by decide +kernel)

private theorem row1032019 : Complete 1032019 :=
  complete_of_check 1032019 34
    0xfffe260dfffaa0a3fff05dc7ffa99fffbe44adfefa97e3fbf04fc7efa9833dbf048c76fa9672dbeffbc36fa7531cbea52c32fa71b1c3ea4bc30fa6c72d9f20d0367c8880c9f2300307ca952d9b2ba4366cacd0c9b2ac4306ca790c8b2974122c9ed0c0b2904102c9d10c032894100c9b5000325f43004a0904012664000326f (by decide +kernel)

private theorem row524115 : Complete 524115 :=
  complete_of_check 524115 26
    0xffff4fff7ffe0ea9fff62f47ff91510ffe45b437f92f50dbe4b6432f94290c3e566c3779ab40d9e8984327a3790c1e9be4366a2450c9a8d74306a6dd0c8af134122bca10c0afd74102bfb10c030fc0100c40c000314783004e6f0401259c0003253 (by decide +kernel)

private theorem row1048403 : Complete 1048403 :=
  complete_of_check 1048403 32
    0xfffe14fdfffaa7a3ffed1147ffa9bb2ffed0a43ffa7a72dfed03437fa78b2dbecfc436fa76f0cbe9cdc30fa6ff2dde67503779a442d9ec020367b05c0c9ec250307b3812d9acf54366b3b90c9ace74306b3650c8acd24122b2d90c0accb4102b2bd0c02cc44100b2a10002c9a430032f50400ca14000324d (by decide +kernel)

public theorem class851 : ∀ b ∈ extensions 10 10 851, Complete b := by
  have known : extensions 10 10 851 = [851,131923,394067,1875,132947,395091,137043,399187,169811,431955,407379,440147,505683,1029971,409427,442195,507731,1032019,524115,1048403] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row851
  · exact row131923
  · exact row394067
  · exact row1875
  · exact row132947
  · exact row395091
  · exact row137043
  · exact row399187
  · exact row169811
  · exact row431955
  · exact row407379
  · exact row440147
  · exact row505683
  · exact row1029971
  · exact row409427
  · exact row442195
  · exact row507731
  · exact row1032019
  · exact row524115
  · exact row1048403

private theorem row627 : Complete 627 :=
  complete_of_check 627 19
    0x3fffd664ffbf5a03fcfd69cfe3f5ae378fd6d4d63f5bc358bd70cd62b5637588d475d2234f375880951d22014375802c0bd200b17f5003eead000c86f00031ff8000c78c00016f6 (by decide +kernel)

private theorem row131699 : Complete 131699 :=
  complete_of_check 131699 17
    0x3fffddf6ffbf87a7fcfe099fe3f811778fdff1d63f7ee758bdf65d62b6747588d865d62043e75802b9bd400fb3a5003eb28400f51810046fa8000c71c0002e42 (by decide +kernel)

private theorem row1651 : Complete 1651 :=
  complete_of_check 1651 27
    0x3fffdb18ffbf6cd3fcfdb50fe3f6db378fdb88d63f6997f0fd78ddc3f5b2750fd621d62f6a0750bd640d62b6a7750ad608d6236ae7488d94dd4235433408d528d40228134008a20c00228f20008cc0000260ab5002632d000993b00024c6800092a80001766 (by decide +kernel)

private theorem row132723 : Complete 132723 :=
  complete_of_check 132723 27
    0x3fffde12ffbf8ccffcfe405fe3f8c2778fe181d63f8057f0fdd40dc3f773350fdde8d62f80c750bd624d62b81a750ad5ecd6238217508d4f0d40227a25008c6c840232201009f58800232900009f74d400985a50025fa840091c8100474e800092380002e96 (by decide +kernel)

private theorem row136819 : Complete 136819 :=
  complete_of_check 136819 30
    0xffff78bbfefe2fbff3f8fdff8fe2edde3f859758fdfddfc3f78f370fdf009c3f78e750fddc9943f74f758bdff9d42f5b3250bd790d62b813750ad6b0942b5dd25028fec840a4020102a150940239221008e64040280e20008e800002815250025de840090e81004786800091580002ece (by decide +kernel)

private theorem row138867 : Complete 138867 :=
  complete_of_check 138867 28
    0xffff792bfefe2dfff3f8f6ff8fe2d1de3f852758fdfa5fc3f796370fdee19c3f787750fddad943f748610fdce9d62f7f0750bd6e8942f5eb210bd7c8840e4100103a188840a4090102a16c84023a70100a07080023ae0000a08c84008ac810047a280008b380002eea (by decide +kernel)

private theorem row147059 : Complete 147059 :=
  complete_of_check 147059 20
    0xffff799bfefe2a7ff3f8efff8fe2b5de3f84bf58fdf8bfc3f7cd770fdec59c3f6c3f50fdd91943f668e10fd837043e432c107ad19040eee40102bb580402e350000af2204011ef80002f06 (by decide +kernel)

private theorem row409203 : Complete 409203 :=
  complete_of_check 409203 19
    0x3fffd747ffbf6f0ffcfdc33fe3f721f78fe2b7fc3f716b70fe27f9c3f6e6c70f949f0c3e4efc10f926f0c1eb384107acfd040eedd0102bb3c0402e2e0000b8f00401252c00031ab (by decide +kernel)

private theorem row933491 : Complete 933491 :=
  complete_of_check 933491 20
    0xfffe3e8ffef94c7ff3e577ff8f9633fc3e5819f0faace3c3ef5ac70fa4eb2c3eeffc30fa2f3043e876cb07c4dc0c1f1760107c5f4040ee7b0102b9d00402db70000b6f8040124bc000318f (by decide +kernel)

private theorem row999027 : Complete 999027 :=
  complete_of_check 999027 25
    0x3fff8de37ffeaebbfef93e77fbeacfbfcf95537f3eac89f4fab063d3ef6fcb4fbc6f7c3eaba8f0fbd871c3e941cb0fbc1b0c3e8c3c10fa1f72d1f3b10b07cf340c1f3db0107cf88040f3830102cdf004033360000ccf40401244c0003173 (by decide +kernel)

private theorem row1031795 : Complete 1031795 :=
  complete_of_check 1031795 26
    0xfffe2fadfffabca3ffef99ffef92977fbead68fefbe2f3dbef7dcb6fbcc33d3ef76cb4fbc8b3c3ef68c70fa5232c3ef0dc30fa32b043e884cb67c8502d1f2760b07ca480c1f2a70107cab8040f2b50102d250040345c0000d18c040123dc0003157 (by decide +kernel)

private theorem row1048179 : Complete 1048179 :=
  complete_of_check 1048179 22
    0xfffe1f0dfffac1e3ffefa7cbffbd332dfef45cb6fbcfb2d3ef29cb0fbc530c3e8d8c10fa24b2dde67c0b67b0242d1ecb10b07b3340c1ece20107b3a4040ecf00102c245040308a4000c1f104010834000313b (by decide +kernel)

public theorem class627 : ∀ b ∈ extensions 10 10 627, Complete b := by
  have known : extensions 10 10 627 = [627,131699,1651,132723,136819,138867,147059,409203,933491,999027,1031795,1048179] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row627
  · exact row131699
  · exact row1651
  · exact row132723
  · exact row136819
  · exact row138867
  · exact row147059
  · exact row409203
  · exact row933491
  · exact row999027
  · exact row1031795
  · exact row1048179

private theorem row883 : Complete 883 :=
  complete_of_check 883 23
    0x3fffde98dfff7b43fefdeb4dfbf7bb37afdf08d6bf7b6778fddc1d63f76975abdea1d62f75b75aad66dd62b55c7588d459d2234ec75880935d22013c75802befd200b10f5003e7ad000c47f00031038000c39c0001a22 (by decide +kernel)

private theorem row131955 : Complete 131955 :=
  complete_of_check 131955 21
    0x3fffde9edfff841bfefe1e3dfbf86577afe15dd6bf850778fdfd5d63f7e775abe109d62f7d275aadb21d62b66d7588d849d62043775802b7fd400f90a5003e0a8400f35810048828000c32c0003056 (by decide +kernel)

private theorem row1907 : Complete 1907 :=
  complete_of_check 1907 30
    0xffff7aeb7ffe138ffbf84737efe154debf85c35afe1a8de3f863358fe1c4dc3f7ff350fe034d6af878358be218d42f6a135aae1fcd62b88d350ada4cd6238943488e26cd42363f3408d918d40246b340091c8c0024792000936c00026b9b50025a6d000970b000241e800090080001a76 (by decide +kernel)

private theorem row132979 : Complete 132979 :=
  complete_of_check 132979 30
    0xffff7b5b7ffe13effbf86af7efe49cdebf92e35afe49bde3f91e358fe463dc3f7f8350fe018d6af865b58be1b2d42f69a35aae31ed62b8ceb50ada30d6238d5b508d8e0d4024642500931884024cd0100a28480024d40000a2a0d400962a500256e84008f2810048ba80008f98000308e (by decide +kernel)

private theorem row137075 : Complete 137075 :=
  complete_of_check 137075 33
    0x3fffdf0bdfff856bfefe173dfbf92ef7afe4d7d6bf92df78fe4b0d63f91ff70fe1689c3f8bc350fe184943f8c335abe15ed62f85eb50bdb80942f6d6b5aae2e6d62b8c0b50adb64942b6fc25029510840a5108102a55c94025132100946804028e72000948400028ee2500255284008e4810048f280008eb800030c6 (by decide +kernel)

private theorem row169843 : Complete 169843 :=
  complete_of_check 169843 38
    0xffff775f7ffe1769fff7fd7fefdfebdfbf920e7efdfd9debf92d27afe161d6bf92625afe1999cbf8ba652fe3219c3f8fb250fe408d6af850a5abe10a94af6c8a50bdb3ed6ab8b2a5aae29294ab6eba50adbca948a52ca12293d2048aad1250294ce840a4fb8102a94c940253aa100940a04029c72000942600029ce2500253684008cf810048bf80008dd80003093 (by decide +kernel)

private theorem row139123 : Complete 139123 :=
  complete_of_check 139123 30
    0xffff7bbf7ffe192ffbf855f7efe49fdebf92bf5afe477de3f924f58fe45bdc3f868270fe328d43f86f250fe344843f8d835abdfd6d62f803b50bda5e942f689a10bd8d6840e4618103a594840a4c38102a57884024ca8100a3d480024d18000a3f0840089e810048a380008a580003077 (by decide +kernel)

private theorem row171891 : Complete 171891 :=
  complete_of_check 171891 38
    0xffff76ef7ffe1ae9fff80b7fefdfb3dfbf919e7efe011debf91f27afe17dd6bf91825afe1b59cbf8c1652fe33d84bf8d6670fe401943f909210fe440d6af7e7a5abdf4a94af66da12bd84a942f67ba10bd882848e4378123ab7c840e4458103a984848a4a08122ab60840a4a78102a96884024ae8100a75480024b58000a77084008898100488780008978000305b (by decide +kernel)

private theorem row147315 : Complete 147315 :=
  complete_of_check 147315 21
    0x3fffdeb7dfff875ffefe11fdfbf867f7afe167d6bf7f7f78fe14bd63f7e9f70fe1139c3f6caf50fdf53943f66fe10fd853043e439c107ab75040ef930102be140402f380000b0e2040121ac000303f (by decide +kernel)

private theorem row409459 : Complete 409459 :=
  complete_of_check 409459 19
    0x3fffd683dfff879bfefdb37dfbf8c9f7afe2efde3f8b4f70fe29b9c3f6edc70f94bb0c3e4f6c10f928b0c1eacf4107ab59040ef8c0102bdf80402f310000bcfc0401213c0003023 (by decide +kernel)

private theorem row180083 : Complete 180083 :=
  complete_of_check 180083 28
    0xffff760f7ffe20f9fff69f7fefdf5fdfbf86ee7efda61debf860e7afdb7fd6bf805e5afda679cbf6d8e52fda2f84bf637c12f918f9c3f6d1e50fd9f7843f622c10f911f049e9634107a97d048ef914103c140048af8a4102c1240402ffc0000b3f2040120cc0003007 (by decide +kernel)

private theorem row442227 : Complete 442227 :=
  complete_of_check 442227 28
    0xffff561f7ffe21e9fff6917fefd9cbdfbf8d0e7efda29debf8c2e7afdb5d9cbf6fbc72f950f0cbe512c12f93179c3f6f4c70f94d70c3e4fdc10f92a70c9e9554127a5710c1ea514107a961048ef834103c11d048af7c4102c1080402ff50000c00c0401205c0002feb (by decide +kernel)

private theorem row507763 : Complete 507763 :=
  complete_of_check 507763 29
    0x3fffd46fdfff88ea7ffd8f51ffe4697fefd85fdfbf8d7e7efd8d91fbe462476f93110dbe4cb472f94450cbe519c12f93331c3e53cc30f9413043e4b0c367a27d0c9e8e54127a3cd0c1e9c54107a74d048ef364103bfe9048af2f4102bfcd04034b70000c43e04011fec0002fcf (by decide +kernel)

private theorem row1032051 : Complete 1032051 :=
  complete_of_check 1032051 32
    0xfffe252dfffabe63ffefa0c7ffa5afffbe43cdfefab763fbef92c7efa5933dbef84c76fa5772dbef37c36fa3d31cbe956c32fa39b04be8a0c70fa53f0c3e8d1c10fa22f2d9f21b0367c8a40c9f23c4127c8b90c1f2354107c89d048f2204103c849048b2194102c82d04032044000c7d904011fd40002fb3 (by decide +kernel)

private theorem row524147 : Complete 524147 :=
  complete_of_check 524147 25
    0x3fffd3c7dfff895a7ffd9111ffe47043ff91dd0dfe4d9436f93490cbe520c12f934f0c3e50bc10f92df0dde6b40367a2990c9e8ec4127a3e90c1e9cc4107a769048ec330103b3dc048af3d4102c005040310a0000c53a04011f0c0002f97 (by decide +kernel)

private theorem row1048435 : Complete 1048435 :=
  complete_of_check 1048435 30
    0xfffe141dfffac3a3ffec4d47ffa5cb2ffec4643ffa4272dfec3f437fa40b2dbec38436fa3ef0cbe8edc12fa29f0c3e8dfc10fa2672dde68303779a602d9ec100367b0780c9ec314127b08d0c1ec2a4107b071048ec154103b01d048ac0e4102b0010402bf94000afad0400bf240002f91 (by decide +kernel)

public theorem class883 : ∀ b ∈ extensions 10 10 883, Complete b := by
  have known : extensions 10 10 883 = [883,131955,1907,132979,137075,169843,139123,171891,147315,409459,180083,442227,507763,1032051,524147,1048435] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row883
  · exact row131955
  · exact row1907
  · exact row132979
  · exact row137075
  · exact row169843
  · exact row139123
  · exact row171891
  · exact row147315
  · exact row409459
  · exact row180083
  · exact row442227
  · exact row507763
  · exact row1032051
  · exact row524147
  · exact row1048435

private theorem row1011 : Complete 1011 :=
  complete_of_check 1011 22
    0xffff7c3b7ffe272d7ff8e7f5bfe287d6bf7af758fdd89d6ef7c8f5abde97d62f758f5aad651d62b5557588d43dd2234e575880919d22013575802d77d200b6bf5003bbed000bd7f0002f438000bc9c0001ca6 (by decide +kernel)

private theorem row132083 : Complete 132083 :=
  complete_of_check 132083 20
    0xffff79ff7ffe28ed7ff8e9b5bfe2bfd6bf84df58fdf93d6ef7cff5abdecfd62f766f5aadb05d62b6667588d82dd62043075802d23d400ee1a5003b4e8400e32810047a78000bc2c0002eef (by decide +kernel)

private theorem row2035 : Complete 2035 :=
  complete_of_check 2035 28
    0xffff7cab7ffe2aad7ff8eef5bfe2a3d6bf846f58fdf5bd43f7ddf5bbde6ad6af7acf58bdd7fd42f5beb5aade0bd62b743f50ad7dad623735f488dcbbd4235fdb408d812d402414b400906ec0023c0a0008eca0002737b500219ad00086db00020ba800082780001cc2 (by decide +kernel)

private theorem row133107 : Complete 133107 :=
  complete_of_check 133107 28
    0xffff798f7ffe2c6d7ff8f5f5bfe2dbd6bf854f58fdfafd43f7f2f5bbde4ed6af7baf58bddb7d42f5b7b5aade27d62b74af50ad7a2d62373cf508d7bed40240da500901a84023a48100a2bc80023ab8000a2d8d40085fa500216284008198100478b800082080002ed3 (by decide +kernel)

private theorem row137203 : Complete 137203 :=
  complete_of_check 137203 30
    0xffff791f7ffe2e2d7ff8fcf5bfe2f7d6bf85bf58fdfe7d43f800e50fe057d6ef78cb5abdf07d62f774f50bd6c2942f5a9b5aade43d62b751f50ad786942b5daa5028fe2840a38f8102a5e894023ffa1008e5a040291120008e76000291825002146840080b8100476f800081280002eb7 (by decide +kernel)

private theorem row169971 : Complete 169971 :=
  complete_of_check 169971 37
    0x3fffdd4bdfff8bfa7ffe049d7ff8fea5ffe09dd6ff8cbe5bfe1edd6bf869e5afe1df94bf87ee50fe0abd6ef785a5bbddfad6af7b6a5abdea294af59ba50bd68ad6ab797e5aade7b94ab5cca50ad74e948a3e3a1228dce048aaed25028faa840a37a8102a9d894023f1a1008e0604029f120008e2200029f82500212a84007f681004753800080480002e9b (by decide +kernel)

private theorem row139251 : Complete 139251 :=
  complete_of_check 139251 27
    0x3fffde2bdfff8c6b5ffe40fd6ff8c4f5afe18bd63f807f50fe03b943f81ce10fe08fd6ef74db5abddc2d62f77bf50bd61a942f578a10bd4e6840e2778103a620840a3188102a604840231f8100a47c80023268000a49884007d38100473780007da80002e7f (by decide +kernel)

private theorem row172019 : Complete 172019 :=
  complete_of_check 172019 37
    0x3fffdd2fdfff8cda7ffe065d7ff90ae5ffe0b9d6ff8d2e5bfe225d6bf870e5afe21794bf88ce12fe24f943f831e10fe0e3d6ef746a5bbdcfed6af769a5abdd6e94af55ca12bd45a942f56aa10bd492848e24d8123abec840e25b8103aa10848a2f58122abd0840a2fc8102a9f484023038100a7fc800230a8000a81884007be8100471b80007cc80002e63 (by decide +kernel)

private theorem row188403 : Complete 188403 :=
  complete_of_check 188403 36
    0xffff73df7ffe3529fff82075ffe44797ff83561ffe0f1d6ff8d9e5bfe24186ff897613fe38384bf89ae10fe0ffd6ef738a5bbdcc686ef72aa13bd35e84af4eca10bd3ea84ce07881339be8848e13c8123ac40840e14a8103aa80848a1eb8122ac24840a1f28102aa6484021f98100a86c80022008000a8888400794810046ff80007a280002e47 (by decide +kernel)

private theorem row147443 : Complete 147443 :=
  complete_of_check 147443 17
    0x3fffde0fdfff87cf5ffe0a3d6ff813f5afdffbd63f7f0f50fdf6f943f676e10fd86f043e440c107ab91040efb60102bebc0402f540000b1de04011b8c0002e2b (by decide +kernel)

private theorem row180211 : Complete 180211 :=
  complete_of_check 180211 25
    0x3fffdd13dfff88ae7ffda99d7ff82fe5ffdad7d6ff81ae5bfda9fd6bf80ce5afda8394bf692e12fd8fb04be46ae50fda13843f629c10f913b049e96a4107a999048ef9f4103c171048af984102c15504030180000b5b204011b1c0002e0f (by decide +kernel)

private theorem row196595 : Complete 196595 :=
  complete_of_check 196595 27
    0x3fffdcdbdfff891e7ffdab5d7ff836e5ffdaf387ff65af5bfe08796ff6aee1bfd94f84ff64cc13f91ff84bf645c12f91c7843f630c10f915704de6ec0127a5c5041ea6d41339bcc048ec480103b430048afa64102c18d040301f0000b78e04011aac0002df3 (by decide +kernel)

private theorem row262131 : Complete 262131 :=
  complete_of_check 262131 24
    0xffff72ff7ffe2639fff65275ffe0f797ff65961ffd98707fe494c17f923704fe486c12f91e3043e45cc1779b5c04de6de0127a421041e9e841339b94048ec410103b414048af4b4102c03d04031180000ba6604011a3c0002dd7 (by decide +kernel)

private theorem row524275 : Complete 524275 :=
  complete_of_check 524275 25
    0x3fffd373dfff8dee7ffd92d1ffe47e43ff921507fe48c437f938105fe4e8c13f938704be4dac10f92fb0dde6bb01779b0804de6c90127a405041e9e141339b40048ec3a0103b3f8048af444102c02104031110000c540040119cc0002dbb (by decide +kernel)

private theorem row1048563 : Complete 1048563 :=
  complete_of_check 1048563 28
    0xfffe07ddfff9bfd3ffe6f847ff9bc52ffe6ea43ff9b8d07fe6dc4b7f9b550dfe6ce417f9b1d04fe6c0412f9ae5043e6b24b779a280dde69f01779aad04de6a441279a75041e69641339a3d048e688410399e9048a681410299cd040266c4000997904006654000195d (by decide +kernel)

public theorem class1011 : ∀ b ∈ extensions 10 10 1011, Complete b := by
  have known : extensions 10 10 1011 = [1011,132083,2035,133107,137203,169971,139251,172019,188403,147443,180211,196595,262131,524275,1048563] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1011
  · exact row132083
  · exact row2035
  · exact row133107
  · exact row137203
  · exact row169971
  · exact row139251
  · exact row172019
  · exact row188403
  · exact row147443
  · exact row180211
  · exact row196595
  · exact row262131
  · exact row524275
  · exact row1048563

private theorem row7 : Complete 7 :=
  complete_of_check 7 22
    0xfffe1e93fef87c0ff3e1f73ecf87f8fb362053ecc8830fb300cc7ec80315fa200be7c8802c1d22009b7ec0084cfa0021a3c800884d2002283e0008bcf000236340008f4e0002443000076180001224000006e (by decide +kernel)

private theorem row524295 : Complete 524295 :=
  complete_of_check 524295 19
    0x3fffad8dffbeb087fcfaa61fb3ea1a7ecda885fb32a287ecc03f5fb200f67e8803bdf2200e17ec00f3cfa003513c800d28f8002c53c000af8e0002b718001db120006ee400018fd (by decide +kernel)

private theorem row786439 : Complete 786439 :=
  complete_of_check 786439 18
    0xfffeefbffefbeabff3f067fecfc079fb36ddf3eccb798fb301197ec80449fa2010b7ec00f58fa003583e000b307800aaada002a3b2800a6bd800264b200096fc00021b3 (by decide +kernel)

private theorem row851975 : Complete 851975 :=
  complete_of_check 851975 19
    0x3fffb933ffbef4fffcfc04ffb3f11cbecdba54fb32e9c3ecc049dfb201207ec010a87b0077bde402c4f6900afeca402b8b7800aa3da002a1f2800a64d800262f2000968c0002197 (by decide +kernel)

private theorem row860167 : Complete 860167 :=
  complete_of_check 860167 28
    0xfffee45dfff9c77ffbef48dfef99f3ff3f00cdfcf99bbfb3f1159ecf999ffb371549ecd9967fb3319a9ecc9673fb30131decc00237b1064ede442d9f6910b59ca442d137b006fdde402c336900af7ca402b6f7800a9cda002a032800a5dd80026132000961c000217b (by decide +kernel)

private theorem row861191 : Complete 861191 :=
  complete_of_check 861191 31
    0x3fffb8fb7ffec6bffefbd077fbec09ffcfc0177f3ebfbfecfc43a7b3ebf4df4fc233793f085fecdc5367b36be6de4dc1dffb331511eccadbf7933070de44c64e691318c8a44c5fa7910b60da442d4b2910b3dde402c176900af0ca402b537800a95da0029e72800a56d80025f7200095ac000215f (by decide +kernel)

private theorem row863239 : Complete 863239 :=
  complete_of_check 863239 28
    0xfffee29dfffb4bfffbef2cdfefb2c7ff3eff0dfcfb2abfb3f1079ecfb28f7d3f0a8de4fc287693f0d9fecdc51a7b36c95de4dc24f69370cbda45c4fe29171389a44c61629131779a442d2f2910b36da402ba72900acdda0029cb2800a4fd80025db2000953c0002143 (by decide +kernel)

private theorem row867335 : Complete 867335 :=
  complete_of_check 867335 20
    0xfffee14dfffb52fffbef17dfefb337ff3efdbdfcfb31bfb3f1009ecfb2ff7d3f0bdde4fc2db693f0e7ca4fc3e6291f0f28a45c4c629131708a442cbf2900ac6ca002923200094cc0002127 (by decide +kernel)

private theorem row998407 : Complete 998407 :=
  complete_of_check 998407 19
    0x3fffa00b7ffed52ffefa36f7fbece2ffcfa6ef7f3ecd4df4fc3223d3f0c18b4fc2ea293f0eb8b47c2ce291f0e48a45c4aa29131698a442ca32900abfca0029072000945c000210b (by decide +kernel)

private theorem row1031175 : Complete 1031175 :=
  complete_of_check 1031175 21
    0x3fff9f2b7ffed59cfffb583ffbe895dfefb3a73fbecf0cf6fc2422dbf0898f4fc2b22d3f0a58a4fc3762d9f0828b47c27a291f0d68a45c48e29131628a442c872900ab8ca0028eb200093ec00020ef (by decide +kernel)

private theorem row1047559 : Complete 1047559 :=
  complete_of_check 1047559 19
    0x3fff9e837ffedc9cfffb75f2ffee8dcb7fc1d22dbf07b8b4fc25e293f0cf8b779c042d9ec4f0b47b44c291ed830a45b938291315b8a442c6b2900ab1ca0028cf2000937c00020d3 (by decide +kernel)

public theorem class7 : ∀ b ∈ extensions 10 10 7, Complete b := by
  have known : extensions 10 10 7 = [7,524295,786439,851975,860167,861191,863239,867335,998407,1031175,1047559] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row7
  · exact row524295
  · exact row786439
  · exact row851975
  · exact row860167
  · exact row861191
  · exact row863239
  · exact row867335
  · exact row998407
  · exact row1031175
  · exact row1047559

end LeapsInBounds.Proofs.AffineGeneralSeven
