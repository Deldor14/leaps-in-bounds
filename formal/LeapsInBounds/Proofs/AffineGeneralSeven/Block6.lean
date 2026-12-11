module

public import LeapsInBounds.Proofs.AffineGeneralSeven.Witness
import Mathlib.Tactic

/-! # Relabeling certificates for six-line prefixes

Each entry records the fifteen new signs, the index of a representative
and the signed permutation carrying it to the full word. Lean checks
all relabelings as well as equality with the admissible suffix spectrum. -/

namespace LeapsInBounds.Proofs.AffineGeneralSeven

private theorem row23 : Complete 23 :=
  complete_of_check 23 26
    0xfffe2f33fef8be8ff3e3013ecf8c20fe3e31d3e8f8c90fb3630f3e8d8cacfb323163e8c8cc8fa223393c888d00d2223473e8802ddf2200a974880251fa0034e3c800d54d20035c3e000d8cf00036a34000b89e000233700007298000114400000a6 (by decide +kernel)

private theorem row524311 : Complete 524311 :=
  complete_of_check 524311 22
    0xfffeb557fefabcdff3ea7c7ecfa7f9fe3e9807e8fa479fb36a057e8da495fb32a0c7e8ca4b1fa227483c889d04fa200e87c880369fa0021d3c800858f8001ad3c000698e00019f18001d7920006e0400018c5 (by decide +kernel)

private theorem row786455 : Complete 786455 :=
  complete_of_check 786455 20
    0xfffeeedffefbe73ff3f059fecfc05dfe3efae7e8fbd4dfb36d683e8db1ccfb32d6f3e8cb1e8fa2274f3e880411fa002243e0006d07800a2cda00284328009e6d80024c32000906c00020b7 (by decide +kernel)

private theorem row1047 : Complete 1047 :=
  complete_of_check 1047 34
    0xfffe49e3fef9294ff3e4ac3ecf92ccfe3e4c83e8f933cfc3e4087e0f8e99fb364ba3e8d9358f8363ad7ecc9304fa324dd3e0c8ed1fa224e43c8893acd22248d7e088eedf02233d74088aa9f8020a53c0082b0d002177380082ccc00217e2000831d00020657e000f41f00035274000b19e00021e700006b980000f840000116 (by decide +kernel)

private theorem row525335 : Complete 525335 :=
  complete_of_check 525335 30
    0xfffeb407fefab5dff3ea597ecfa751fe3e95d7e8fa3d1fc3e85a7e0fa06dfb369db7e8da3edf8368227ecca789fa329027e0ca0a5fa226ca3c889b0cf82261b3c089850f8020433c008128e0020511800977820026a2000097adf8000f73c0003c0e0000e918001d2520006cb40001871 (by decide +kernel)

private theorem row787479 : Complete 787479 :=
  complete_of_check 787479 30
    0xfffeedfffefbe3bff3f0487ecfbfedfe3ef847e8fbcddfc3eed57e0fb8d1fb36cf83e8db0d0f836bc43eccb3fcfa32c3b3e0caf2cfa226d13e089888f80203c1e00972468025d00a009a5060025d708009a6c000272e3e0003f87800a25da00282728009dfd80024a720008ffc000209b (by decide +kernel)

private theorem row795671 : Complete 795671 :=
  complete_of_check 795671 33
    0x3fffbb47ffbef80ffcfc113fb3eff47f8fbdf5fa3ef307f0fbb397c3ee737e0fb8b5783edb67ecdc009fa36f3e7e0db8ed7836dbd7eccc025fa32f457e0cb9097832dc45e04b72d6812d5b4a04b3ad7802b951a00ae702802c1a1800ae8c2002c210000aedd7800a1eda00280b28009d8d800248b20008f8c000207f (by decide +kernel)

private theorem row861207 : Complete 861207 :=
  complete_of_check 861207 38
    0xfffee30dfffc94fffbef33dfefc853ff3eff7dfcfc81bfb3f4b9decfc7ff7d3f4935e4fd16d7c3f37b5e0fccd5fb3710b1ecdc7c779374625e0dccf1fb331121eccc67779334695e0ccd0d79134705a44d0a929133e45e04cd2968132fd4a04cac178031c31a00c72828032251800c744200322c0000c7957800a17da0027ef28009d1d800246f20008f1c0002063 (by decide +kernel)

private theorem row797719 : Complete 797719 :=
  complete_of_check 797719 30
    0xfffeecaffefbde7ff3f03dfecfbf99fe3ef767e8fbc89fc3eec75f0fb9b1f83ee1f5e0fb6a1683ed3f7ecdbfb5fa36f297e0db8997836daf5a0db5196816d4d4a05b33d6812d544a04b3916802baa0a00b0a06002bb10800b0bc0002bb05a0027d328009cad800245320008eac0002047 (by decide +kernel)

private theorem row863255 : Complete 863255 :=
  complete_of_check 863255 38
    0xfffee22dfffcb47ffbef25dfefc9dbff3efe9dfcfc9bffb3f4b2decfc9a37d3f48c5e4fd135693f40e5f0fcdd1783f3275a0fcb85fb371041ecdc96b79374545a4dd055783732e5a0dcba1691741c4a45cf3d68172ef4a05ca5169134234a44cf7568132f64a04caa568031d80a00c8cc60031df0800c8e800031de5a0027b728009c3d800243720008e3c000202b (by decide +kernel)

private theorem row801815 : Complete 801815 :=
  complete_of_check 801815 21
    0x3fffbaf3ffbef6bffcfc0dbfb3efdf7f8fbdbdfa3ef1b7f0fbb017c3ee657e0fb861783eda15a0fb4e1283ecba4a07b3052816cc84a04b3592802cde0800b09d0002ba94a0026f320008dcc000200f (by decide +kernel)

private theorem row932887 : Complete 932887 :=
  complete_of_check 932887 19
    0x3fffa123ffbe94bffcfa91ffe3eac5ff0facbb7c3f1674f0fc4a12c3f0e24a0fc2c52c1f0e94a07c2e128170bf4a04c31c2802cd70800b3940002d550a0026d720008d5c0001ff3 (by decide +kernel)

private theorem row867351 : Complete 867351 :=
  complete_of_check 867351 28
    0xfffee0ddfffcbb7ffbef10dfefca4bff3efd4dfcfca2ffb3f4abdecfca137d3f4855e4fd119693f4074a4fceeb7c3f36d5e0fcc81683f2da4a0fc9fd291f3c14a07ca1929173c84a05ca3529133d64a04ca6d28032a30800c8c900031d74a0026bb20008cec0001fd7 (by decide +kernel)

private theorem row998423 : Complete 998423 :=
  complete_of_check 998423 28
    0xfffe7f4dfffcbd3ffbe8cddfefca9fff3e9addfcfca677d3f4bf8f4fd2172d3f446ca4fd01f7c3f4cb4f0fd1df2c3f431ca0fcfaf2d1f3e90a47d0bc2c1f4050a07d11029174750a05d20c29134cd8a04d2f8280329c0800caa800032f70a00269f20008c7c0001fbb (by decide +kernel)

private theorem row1031191 : Complete 1031191 :=
  complete_of_check 1031191 29
    0x3fff9ef37fff2fbcfffcc0bffbe887dfefcabb3fbf2b5cf6fd24f2dbf45bcf4fd2332d3f44dca4fd03b3c3f47ecb0fd0e3283f3f2cb67c8f82d1f2bc0a47cc242c1f2d80a07cc78291735d0a05cdac29134c68a04d32428033d70800cf7800034240a00268320008c0c0001f9f (by decide +kernel)

private theorem row1047575 : Complete 1047575 :=
  complete_of_check 1047575 26
    0xfffe792dfffcd233fff356cbffce572dff469cb6fd18b2d3f454ca4fd0572c3f43fca0fcfe72dde7080b67b1582d1ed1a0a47b6282c1ed360a07b67c2916e550a05b98c291315e0a04c594280316c0800c5cc00031810a00266720008b9c0001f83 (by decide +kernel)

public theorem class23 : ∀ b ∈ extensions 10 10 23, Complete b := by
  have known : extensions 10 10 23 = [23,524311,786455,1047,525335,787479,795671,861207,797719,863255,801815,932887,867351,998423,1031191,1047575] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row23
  · exact row524311
  · exact row786455
  · exact row1047
  · exact row525335
  · exact row787479
  · exact row795671
  · exact row861207
  · exact row797719
  · exact row863255
  · exact row801815
  · exact row932887
  · exact row867351
  · exact row998423
  · exact row1031191
  · exact row1047575

private theorem row55 : Complete 55 :=
  complete_of_check 55 24
    0xfffe3713fef8de0ff3e37f3ecf8e18fe3e3943e8f8e6cf23e3a93ecd8e34fa363a23c8d8ec0f2263b734898f14f2223be34888f30f2200a274880235f2003d334800f68f00036074000b6de00022c7000070d800010d400000c2 (by decide +kernel)

private theorem row524343 : Complete 524343 :=
  complete_of_check 524343 19
    0x3fffad39ffbeaec7fcfa9d5fb3e9f07f8fa5e5fa3e9107c8fa2b9fb369f77e8da45df2368b57c899cccf22273a3c88034df20020f3c000660e00019118001d5d20006d9400018a9 (by decide +kernel)

private theorem row1079 : Complete 1079 :=
  complete_of_check 1079 35
    0x3fff93c8ffbe4f93fcf9400fb3e5073f8f9454fa3e51c3c8f9331fc3e4017e0f8e61f03e3217ecd9438fa365233c8d934df83639f7c0d8ca1f2264da748991e1f02632f74098a39f2224e174889219f02233674088a8df0020ba34008614e0020c13000863080020c040008179f00034b74000afde0002177000069d80000f140000132 (by decide +kernel)

private theorem row525367 : Complete 525367 :=
  complete_of_check 525367 29
    0x3ffface5ffbead07fcfa949fb3e9c67f8fa559fa3e8e67c8fa281fc3e8537e0fa035f03e7d57ecda735fa368ed7c8da29df8368147c0d9f71f2266b53c099818f2226bc3c089834f0020583800817c60025e508009aa400025e47c000388e0000db18001d0920006c440001855 (by decide +kernel)

private theorem row3127 : Complete 3127 :=
  complete_of_check 3127 35
    0x3fff9534ffbe5543fcf956cfb3e5623f8f94f1fa3e5047c8f92c1fc3e3f37e0f8e0df03e305780f87edfb365693e8d942df2364b77e0d8e29f03630c780d8809f2264be74899171f026313740989c9e026209700985a1e0060cf300185bd800609d400180d1e0020c8300085f580020b240008141e0002107000066580000e34000016a (by decide +kernel)

private theorem row527415 : Complete 527415 :=
  complete_of_check 527415 32
    0xfffeb327fefab25ff3ea4b7ecfa6c5fe3e94f7e8fa345f23e88b7f0fa131f83e7f87c0f9f01e03e7967ecda6fdfa368df7c8da265f8368067c0d9f39e0367a47c899ab8f0265ff380997e0e00606d180197cc200668c40019705e002066180097b020026a140009775e0000d418001ced20006bd40001839 (by decide +kernel)

private theorem row535607 : Complete 535607 :=
  complete_of_check 535607 30
    0xfffeb2b7fefab09ff3ea447ecfa6a9fe3e9487e8fa329f23e8847f0fa115f83e7f17c0f9ee5e03e78f580f9c45fb369b87e8da361f2368927e0d9ffdf0367c7780d9e75603671858059c7d201667e58019c992006685400196e9600272d48009a6900025d658001cd120006b64000181d (by decide +kernel)

private theorem row797751 : Complete 797751 :=
  complete_of_check 797751 31
    0x3fffbb0fffbef72ffcfc0cdfb3efd17f8fbda1fa3ef0d7f0fbae57c3ee5e7e0fb829783ed935a0fb48d603ec5f7ecdbf61fa36f147e0db8457836d9a5a0db4a96036c665a05b4c52816cb35805b1b52016c0b5801aefc2006c124001ae356002bb80800b0810002ba2580022cb20008a4c0001f67 (by decide +kernel)

private theorem row863287 : Complete 863287 :=
  complete_of_check 863287 37
    0x3fffb86f7fff3feffefbc7b7fbf3b1ffcfbf8b7f3f3aafecfd2a17b3f3a3df4fd1f9793f4385a4fcfc97c3f3665e0fcc49683f2c5580fc91dfb370fd1ecdce73793743f5a4dcfe578373195a0dcb31603724e5a45d00129173b35a05cb4d28172785805c95520172165801c7b4200721d4001c6ed60031e60800c8ad00031d0580022af200089dc0001f4b (by decide +kernel)

private theorem row539703 : Complete 539703 :=
  complete_of_check 539703 21
    0x3fffac91ffbeabb7fcfa8f5fb3e9a37f8fa505fa3e8c37c8fa1f5fc3e83e7e0f9fa9f03e7b2780f9e21603e70a480f9989201e669480599c12006677400196cd20026934000973d20006af40001801 (by decide +kernel)

private theorem row801847 : Complete 801847 :=
  complete_of_check 801847 24
    0xfffeeb5ffefbd93ff3f02ffecfbf29fe3ef617e8fbc19fc3eeb25f0fb95df83ee035e0fb631683ed1c4a0fb279603ec58480fafbd281eca54807afd92816cac4805aff52006c044001ae192002c194000ae6d2000896c0001f2f (by decide +kernel)

private theorem row932919 : Complete 932919 :=
  complete_of_check 932919 21
    0x3fffa107ffbe944ffcfa903fe3eabeff0fac9f7c3f1604f0fc4852c3f0d44a0fc271203f0804b07c36d281f0a34807c21d28170aa4805c2392006cf30001b58c2002cec0000b570200088fc0001f13 (by decide +kernel)

private theorem row867383 : Complete 867383 :=
  complete_of_check 867383 30
    0xfffee06dfffd06bffbef09dfefcf37ff3efcddfcfcf1bfb3f4a4decfceff7d3f4775e4fd0c5693f3eb4a4fc9ff7c3f35f5e0fcc2d683f2be4a0fc98f603f240480fc7eb291f3a54a07c9a9201f2014a45ceb128172714805c821200720f4001c6d120032244000c7252000888c0001ef7 (by decide +kernel)

private theorem row998455 : Complete 998455 :=
  complete_of_check 998455 29
    0x3fff9fb77fff421ffefa31b7fbf3dbffcfa69b7f3f3d4df4fd32f3d3f36dcb4fcc83293f2dadf0fd3133c3f35fcb0fcc2f283f2bec80fc9032d1f3f00a47d0d82c1f40c0a07d12c201f4590a45d1f0281748a0805d24420072b80001cc1420032b10000cbf82000881c0001edb (by decide +kernel)

private theorem row1031223 : Complete 1031223 :=
  complete_of_check 1031223 30
    0xfffe7b5dfffd0a33fff389ffefa2037fbf3e2cfefce0b3dbf37bcb6fccd73d3f374cb4fcc9f293f2e1cf0fcd9b2c3f312ca0fcb17203f247cb67c9142d1f2c30a47cc402c1f2df0a07cc94201f3330a45cd9028173720805cde420073800001ce1c20033e50000d0ac200087ac0001ebf (by decide +kernel)

private theorem row1047607 : Complete 1047607 :=
  complete_of_check 1047607 27
    0x3fff9e2f7fff46ecfffce432fff351cb7fcd0f2dbf33ccb4fccbb293f2e8cb0fcc67283f2ccc80fc93b2dde70f0b67b1742d1ed210a47b6442c1ed3d0a07b698201edb40a45b9702816e6a0805b9c42006e780001b9fc200317a0000c6202000873c0001ea3 (by decide +kernel)

public theorem class55 : ∀ b ∈ extensions 10 10 55, Complete b := by
  have known : extensions 10 10 55 = [55,524343,1079,525367,3127,527415,535607,797751,863287,539703,801847,932919,867383,998455,1031223,1047607] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row55
  · exact row524343
  · exact row1079
  · exact row525367
  · exact row3127
  · exact row527415
  · exact row535607
  · exact row797751
  · exact row863287
  · exact row539703
  · exact row801847
  · exact row932919
  · exact row867383
  · exact row998455
  · exact row1031223
  · exact row1047607

private theorem row119 : Complete 119 :=
  complete_of_check 119 17
    0x3fff8f84ffbe3e83fcf8fbcfb3e3f63f8f8ff4fa3e4043c8f902cd23e412348b9064d2264203488909cd220086748010b8d0002d4700006f18000106400000de (by decide +kernel)

private theorem row1143 : Complete 1143 :=
  complete_of_check 1143 26
    0xfffe52a3fef94c4ff3e5383ecf94fcfe3e5463e8f9449f23e4c5748f918dfc3e3fa7e0f8e45f03e31a740f89e5d22e46a740b8a01d22647174098a1dd22247f74088a55d00229d3000861180020b94000815dd0002b87000068180000ea4000014e (by decide +kernel)

private theorem row3191 : Complete 3191 :=
  complete_of_check 3191 29
    0x3fff95c0ffbe5773fcf95f8fb3e5587f8f94d5fa3e4fd7c8f92a5d23e4477f0f8fb1f83e37c7c0f8bf9d03e25d780f87d1c03e14c748b9139d02e264700b854dd226455740989adc02615a700185858006096400180b5c002176600082ad00020497000064980000dc40000186 (by decide +kernel)

private theorem row7287 : Complete 7287 :=
  complete_of_check 7287 27
    0x3fff9614ffbe58c3fcf95d1fb3e5517f8f94b9fa3e4f67c8f9289d23e4397f0f8f95f83e3757c0f8bddd03e24f780f87b5c03e13e600f81e9d22e440740b8959c02e145600b8205800e08840038061800608f4001809980020a44000810980000d5400001a2 (by decide +kernel)

private theorem row15479 : Complete 15479 :=
  complete_of_check 15479 21
    0x3fff964cffbe5827fcf95b5fb3e54a7f8f949dfa3e4ef7c8f926dd23e4327f0f8f79f83e36e7c0f8bc1d03e248780f8799c03e137600f81cd003e003c0078029000e0114001807d000203b400001be (by decide +kernel)

private theorem row539767 : Complete 539767 :=
  complete_of_check 539767 20
    0xfffeb1d7fefaad1ff3ea367ecfa671fe3e93a7e8fa2f1f23e8767f0fa0ddf83e7e37c0f9eade03e781580f9c0d203e654400f965f201e65b40079679000e5a5400196b100025c8400017e5 (by decide +kernel)

private theorem row801911 : Complete 801911 :=
  complete_of_check 801911 22
    0xfffeeaeffefbd77ff3f028fecfbf0dfe3ef5a7e8fbbfdfc3eeab5f0fb941f83edfc5e0fb615683ed154a0fb243603ec51480faf87003e654ca07b25d201ebe84007adc5000eb784001adfd0002b9440001e87 (by decide +kernel)

private theorem row932983 : Complete 932983 :=
  complete_of_check 932983 19
    0x3fffa0ebffbe93dffcfa8e7fe3eab7ff0fac837c3f159cf0fb9432c3ed85ca0fb457203ec51c00f9c0f2c1f0cd4a07c255201f0794007c1c9000ee900001b7680002dcc00001e6b (by decide +kernel)

private theorem row867447 : Complete 867447 :=
  complete_of_check 867447 27
    0x3fffb7ff7fff13dffefbc0b7fbf136ffcfbf1b7f3f12ffecfd2777b3f0f0df4fc4a3793f0e2da4fc2c7293ecbadf0fc487783f0d4da0fc273283ec9ed80fc203203ebefc00f998b291f39e4a07c971201f1f34007c67d000f1a64001c6b500031c240001e4f (by decide +kernel)

private theorem row998519 : Complete 998519 :=
  complete_of_check 998519 26
    0xfffe7e6dfffc60fffbe8bfdfefc5d7ff3e99fdfcfc5bb7d3f167cf4fb9972d3eda1ca4fb4e37c3f160cf0fb95f2c3ed8cca0fb473203ec58c00f9c2b2d1f3f70a47d0f42c1f4130a07d148201f4600007d19c000f3980001cd64000334b00001e33 (by decide +kernel)

private theorem row1031287 : Complete 1031287 :=
  complete_of_check 1031287 27
    0x3fff9ebb7fff18acfffba07ffbe879dfefc5f33fbee7acf6fb9cf2dbedb6cf4fb9b32d3eda8ca4fb4ff3c3ee5ecb0fb64f283ed23c80fb17f003e711cb67c9302d1f2ca0a47cc5c2c1f2e60a07ccb0201f33a0007cd04000f34f0001ce38000347100001e17 (by decide +kernel)

private theorem row1047671 : Complete 1047671 :=
  complete_of_check 1047671 24
    0xfffe784dfffc6473ffee88cbffb74b2dfedc4cb6fb6f72d3edafca4fb51b2c3ed9aca0fb4ab203ec66c00f9c632dde7160b67b1902d1ed280a47b6602c1ed440a07b6b4201edbb0007b708000edd00001ba18000318f00001dfb (by decide +kernel)

public theorem class119 : ∀ b ∈ extensions 10 10 119, Complete b := by
  have known : extensions 10 10 119 = [119,1143,3191,7287,15479,539767,801911,932983,867447,998519,1031287,1047671] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row119
  · exact row1143
  · exact row3191
  · exact row7287
  · exact row15479
  · exact row539767
  · exact row801911
  · exact row932983
  · exact row867447
  · exact row998519
  · exact row1031287
  · exact row1047671

private theorem row631 : Complete 631 :=
  complete_of_check 631 17
    0x3fffd728ffbf5d13fcfd760fe3f5df378fd798d63f5ed348fd7d0d62f5fb348bd808d2276093488d379d22007f74801ddfd000770f0001d8b800074dc0001712 (by decide +kernel)

private theorem row1655 : Complete 1655 :=
  complete_of_check 1655 27
    0x3fffdba4ffbf6f03fcfdbdcfe3f6fe378fdb61d63f68b748fd8ddfc3f5dc770fd6add43f57a740fd4edd62f692748bd8f9d42f581740bd509d2276457409d525d22364c7408d544d00229630008a90800233700009846d000769f0001d6f8000746c0001782 (by decide +kernel)

private theorem row3703 : Complete 3703 :=
  complete_of_check 3703 29
    0x3fffdc14ffbf70c3fcfdc4cfe3f6f4778fdb45d63f67d748fd889fc3f5d5770fd691d43f56c740fd499c03f4fc758bda11d22f629750bd5cdd02f52d700bd40dd2276307409d4d1c02750a70018ac88006345000198b6c0022ab20008cf80002618b0001d53800073fc000179e (by decide +kernel)

private theorem row7799 : Complete 7799 :=
  complete_of_check 7799 27
    0x3fffdc68ffbf7213fcfdc25fe3f6ed778fdb29d63f66f748fd851fc3f5ce770fd675d43f55e740fd461c03f4ee600fd365d62f676748bd86dd42f565740bd47dc02f4f5600bd381800e4250003990a80063ca000198d280023bc0000987e8000738c00017ba (by decide +kernel)

private theorem row138871 : Complete 138871 :=
  complete_of_check 138871 28
    0xffff7d0ffefe2c3ff3f8ec7f8fe299de3f844758fdf51fc3f79d370fdea99c3f780750fdd75943f741610fdccd803f72c758bdf6dd42f5c1250bd7e4842f600200bd81c840e4170103a1a4800e41e0003a1c080063c30001a0c480023b50000a0a88000731c0001cab (by decide +kernel)

private theorem row15991 : Complete 15991 :=
  complete_of_check 15991 19
    0x3fffdca0ffbf7177fcfdc09fe3f6e6778fdb0dd63f668748fd835fc3f5c7770fd659d43f557740fd445c03f4e7600fd34b003e073c0079942000e649800198ee0002626800017d6 (by decide +kernel)

private theorem row147063 : Complete 147063 :=
  complete_of_check 147063 22
    0xffff7c9ffefe28bff3f8e8ff8fe27dde3f7b1f58fdd93fc3f7c6770fde8f9c3f596f50fdd5b943f557e10fd447043e248e00fd39f003e137c107ad6d001eb694103bbc8000ebdd8001af5a0002bcf80001c8f (by decide +kernel)

private theorem row409207 : Complete 409207 :=
  complete_of_check 409207 20
    0xffff5caffefdba7ff3f705ff8fdc6bde3f7cdff0fdca3dc3f7c6e70fd71f1c3e3dec30f8dbb043e2f0c00f879b0c1eb4d4107ad51001eb624103bbac000eef90001b9280002e4300001c73 (by decide +kernel)

private theorem row933495 : Complete 933495 :=
  complete_of_check 933495 21
    0x3fff8f87ffbe52affcf95c3fe3e585ff0f964f7c3eb1c8f0fbaaf1c3e837cb0fb7f30c3e7e3c10f9eaf003e781cb07c4f80c1f1840107c62c001f1920103ba08000ee890001b74c0002dc500001c57 (by decide +kernel)

private theorem row999031 : Complete 999031 :=
  complete_of_check 999031 26
    0xfffe371dfffad36ffbe4f2dfeface2ff3e54ddfcfacc67d3eb2a8f4fbb032d3ee18df0fac8e3c3eeb2c70fa0fb2c3ee03c30f9fab043e7b2c00f9e232d1f3fe0b07d0680c1f4210107d0a0001f46e0103ce28000f3910001cd48000334400001c3b (by decide +kernel)

private theorem row1031799 : Complete 1031799 :=
  complete_of_check 1031799 27
    0x3fff8bcf7ffeb548fffbbabffbe49edfefacfe3fbeedccf6fbb3b2dbee2dcf4fbb1f2d3ee1fcf0fbae71c3e845cb0fb82b0c3e7f1c10f9ee7003e78fcb67c94c2d1f2d10b07cbb40c1f2f40107cbec001f3480103cc08000f3560001ce54000346a00001c1f (by decide +kernel)

private theorem row1048183 : Complete 1048183 :=
  complete_of_check 1048183 23
    0x3fff87a77ffeb628fffbbe32ffee49cb7fb90b2dbee3bcb4fb89b2c3ee11c30f9fff043e7c7c00f9e772dde71d0b67b1ac2d1ed2f0b07b52c0c1ed520107b564001edc90103b580000edd70001ba34000307540001c03 (by decide +kernel)

public theorem class631 : ∀ b ∈ extensions 10 10 631, Complete b := by
  have known : extensions 10 10 631 = [631,1655,3703,7799,138871,15991,147063,409207,933495,999031,1031799,1048183] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row631
  · exact row1655
  · exact row3703
  · exact row7799
  · exact row138871
  · exact row15991
  · exact row147063
  · exact row409207
  · exact row933495
  · exact row999031
  · exact row1031799
  · exact row1048183

private theorem row887 : Complete 887 :=
  complete_of_check 887 20
    0xffff7c937ffdf40ffbf79a77efde4ddebf78c75afde15de3f74d758fdd19d23f73875abddf9d62f73f748bdcc5d22772a7488d35dd22007874801be7d0006f2f0001b9380006cfc0001a3e (by decide +kernel)

private theorem row1911 : Complete 1911 :=
  complete_of_check 1911 29
    0x3fffe288dfff8b03fefe2a4dfbf8b737afe2f8d6bf8cc378fe314d63f8d3348fe368dc3f814350fe06cd03f82235abe1ead62f888b48be23ed42f6a8340bdabcd227896b409d950d2238e13408d934d0024803000921c80024e200009b02d0006ebf0001b7780006c8c0001a92 (by decide +kernel)

private theorem row3959 : Complete 3959 :=
  complete_of_check 3959 31
    0x3fffe3a0dfff8e97fefe3bcdfbf8f637afe3f4d6bf8fe778fe410d63f90b348fe448dc3f829350fe0c0d03f837300fe0f8d6af826b58be0b6d22f834b50bdad8d02f6bd300bd962d22783bb409d96cc02766230019254800648b80019b72c00248e200093a400026c7b0001b5b80006c1c0001aae (by decide +kernel)

private theorem row8055 : Complete 8055 :=
  complete_of_check 8055 29
    0x3fffe271dfff8a37fefe2a9dfbf8b177afe2e1d6bf8bf778fe319d63f8cd748fe351dc3f87d350fe22cd03f892300fe264803f8df35abe046d62f818b48be07ed42f6a5b40bdab2c02f651a00bd92a800e47d80039bc6800648480019b8e80024df80009b3a80006bac0001a7b (by decide +kernel)

private theorem row139127 : Complete 139127 :=
  complete_of_check 139127 30
    0xffff7b4f7ffe105ffbf84ef7efe13ddebf85675afe175de3f864758fe1addc3f876270fe1e5d43f884250fe21d843f88e600fe255d6af7fcb58be02ad42f69ea50bda42842f63ca00bd90e840e4688103a5b0800e46f8003a5cc80064768001a42880024d88000a40c80006b3c0001a5f (by decide +kernel)

private theorem row171895 : Complete 171895 :=
  complete_of_check 171895 36
    0xffff767f7ffdf459fff7d87fefdf97dfbf7e667efdfb5debf7f467afdfedd6bf80265afe0259cbf810652fe05d84bf81e670fe095943f82c610fe0cd803f83a75abdfba96af7d9a52bd9d284af619a50bda0a842f627a00bd8ba848e43e8123ab98840e44c8103a9a0800e4538003a9bc800645a8001a7a880024bc8000a78c80006acc0001a43 (by decide +kernel)

private theorem row16247 : Complete 16247 :=
  complete_of_check 16247 20
    0xffff7c377ffde73ffbf7ca77efde57debf78ef5afdd3fde3f787f58fdd23d23f73af70fde03d43f741f40fdccfc03f72ce00fd367003e07ac0079bfe000e6f880019baa00026d580001a27 (by decide +kernel)

private theorem row147319 : Complete 147319 :=
  complete_of_check 147319 23
    0x3fffde9bdfff7a77fefdeb9dfbf7b577afdeffd6bf772f78fdee3d63f76bf70fdeab9c3f59df50fdd77943f55ee10fd463043e24fe00fd3bb003e13ec107abe5001eb0e4103be84000ec4d8001b11a0002c3f80001a0b (by decide +kernel)

private theorem row409463 : Complete 409463 :=
  complete_of_check 409463 20
    0xffff599f7ffddf5ffbf6c6f7efde11debf78b778fde49dc3f799670fd73b1c3e3e5c30f8dd7043e2f7c00f87b70c1eaeb4107abc9001eb074103be68000efa80001bd340002f46000019ef (by decide +kernel)

private theorem row180087 : Complete 180087 :=
  complete_of_check 180087 29
    0x3fffdd67dfff75a67ffd703ffbf76177efdda19fbf5b9f7afddbd9ebf5b2f5afdde796bf588e72fd6af94bf57ae12fd4ef04be279e70fd693943f56ce10fd49b043e25de00fd3f3003e14cc127a619041ea824007aa79048efb44103c178000ed118001b42a0002d03800019d3 (by decide +kernel)

private theorem row442231 : Complete 442231 :=
  complete_of_check 442231 28
    0xffff55af7ffdcf99fff5f8ffefd9afdfbf74567efd7abdebf74c67afd78f9cbf5dcc72f8feb0cbe391c12f8c6b9c3f5d5c70f8fb30c3e37cc10f8bfb003e1f4c327a5e1049e97f4307a9d1041ea7b4007aa5d048efad4103c15c000f0650001c044000300a000019b7 (by decide +kernel)

private theorem row507767 : Complete 507767 :=
  complete_of_check 507767 29
    0x3fffd453dfff73067ffd7ff1ffe416ffefd843dfbf73767efd7c71fbe40fc76f90230dbe3a6c72f90070cbe398c12f8c871c3e3f3c30f8e0f043e305c00f87ef0d9e8ad4327a43d049e91d4307a7bd041e9fd4007a865048ef524103c059000f01d4001c47600031168000199b (by decide +kernel)

private theorem row1032055 : Complete 1032055 :=
  complete_of_check 1032055 32
    0xfffe24bdfffad6e3ffeef1c7ffa1a3ffbe435dfefad1a3fbeee3c7efa1873dbeed5c76fa16b2dbee34c36fa06f1cbe853c32fa03704be7d5c70fa1330c3e7f8c10f9f03003e796cb67c7bd0d9f1e84327c785049f1d34307c769041f1cc4007c715048f1be4103c6dd000f1b04001c6a500031a24000197f (by decide +kernel)

private theorem row524151 : Complete 524151 :=
  complete_of_check 524151 25
    0x3fffd3abdfff72967ffd81b1ffe41dc3ff8f0b0dfe3b4c36f8eb70cbe39fc12f8ca30c3e38ac10f8c33003e202c3779cc80d9e8b44327a459049e9244307a7d9041ea044007a881048ec720103b59c000edde0001ba50000315580001963 (by decide +kernel)

private theorem row1048439 : Complete 1048439 :=
  complete_of_check 1048439 30
    0xfffe13adfffada63ffebdd47ffa1bf2ffebd643ffa0c32dfebcf437fa0a72dbebc8436fa08b0cbe814c12f9f730c3e806c10f9f3b003e7a4cb779c900dde72b0b67af050d9ebba4327aecd049eba54307aeb1041eb9e4007ae5d048eb904103ae25000eb824001aded0002b7440001947 (by decide +kernel)

public theorem class887 : ∀ b ∈ extensions 10 10 887, Complete b := by
  have known : extensions 10 10 887 = [887,1911,3959,8055,139127,171895,16247,147319,409463,180087,442231,507767,1032055,524151,1048439] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row887
  · exact row1911
  · exact row3959
  · exact row8055
  · exact row139127
  · exact row171895
  · exact row16247
  · exact row147319
  · exact row409463
  · exact row180087
  · exact row442231
  · exact row507767
  · exact row1032055
  · exact row524151
  · exact row1048439

private theorem row1015 : Complete 1015 :=
  complete_of_check 1015 19
    0x3fffdc9fdfff719f5ffdc13d6ff6e8f5afdb17d63f66af48fd83fd6ef5c9f5abd663d62f559f48bd44fd2274e9f488d353d2200717480192bd000643f00018d78000620c00017bf (by decide +kernel)

private theorem row2039 : Complete 2039 :=
  complete_of_check 2039 27
    0x3fffdc51dfff720f5ffdc2fd6ff6eff5afdb33d63f671f48fd85bd43f678f40fd877d6ef5d0f5abd67fd62f560f48bd46bd42f567f40bd487d2274f0f409d3dfd2234dbf408d38bd002422b0008f1e80023b980009cfad00063cf00018bb8000619c00017a3 (by decide +kernel)

private theorem row4087 : Complete 4087 :=
  complete_of_check 4087 29
    0x3fffdbfddfff70675ffdc4bd6ff6f6f5afdb4fd63f67ff48fd893d43f686f40fd8afc03f632f5bbd75fd6af5a6f58bd5bbd22f528f50bd5d7d02f52ff00bd4dbd2274fef409d417c02750cf0018abe80062a880019d6ac002342a0008cee0002745b000189f8000612c0001787 (by decide +kernel)

private theorem row8183 : Complete 8183 :=
  complete_of_check 8183 27
    0x3fffdb8ddfff6ea75ffdbc5d6ff6fdf5afdb6bd63f68df48fd8e7d43f694f40fd903c03f647e00fd93bd6ef5def5abd6b7d62f57cf48bd4f7d42f583f40bd513c02f54be00bd54b800e29380039dbe80062a180019d86800233480009d32800060bc000176b (by decide +kernel)

private theorem row139255 : Complete 139255 :=
  complete_of_check 139255 27
    0x3fffdb01dfff6c775ffdb39d6ff6d575afdb87d63f69bf50fda8b943f6a9e10fdac3803f655f5bbd797d6af5b4f58bd62bd42f591e50bd5fe842f540a00bd51e840e27e8103a63c800e2858003a658800628c8001a4d0800232d8000a4b48000604c000174f (by decide +kernel)

private theorem row172023 : Complete 172023 :=
  complete_of_check 172023 35
    0x3fffd995dfff66c67ffd9cdd7ff67a65ffda05d6ff68865bfda3dd6bf69665afda7594bf6a4612fdaad943f6b7e10fdafb803f65cf5bbd7b396ef5faf5abd6ef96af5c2e52bd58e84af51da50bd5c6842f52ba00bd4ca848e2548123ac08840e2628103aa2c800e2698003aa4880062708001a85080023118000a83480005fdc0001733 (by decide +kernel)

private theorem row188407 : Complete 188407 :=
  complete_of_check 188407 34
    0xffff60a77ffd8459fff61875ffd87d97ff62661ffd8b5d6ff63465bfd8ed86ff642613fd92584bf650610fd95d803f663f5bbd7cf96ef601e1bbd82384ef4dea12bd3ce842f501a00bd42284ce07f81339de0848e1438123ac5c840e1518103aa9c800e1588003aab880061668001a8c080022078000a8a480005f6c0001717 (by decide +kernel)

private theorem row16375 : Complete 16375 :=
  complete_of_check 16375 17
    0x3fffd711dfff5cb75ffd749d6ff5d975afd781d63f5e7748fd7b9d43f5f5740fd7f1c03f603600fd383003e081c0079df6000e77680019da20002753800016fb (by decide +kernel)

private theorem row147447 : Complete 147447 :=
  complete_of_check 147447 19
    0x3fffd64ddfff59a75ffd685d6ff5a875afd6bdd63f5b6750fd6f5943f565e10fd47f043e256e00fd3d7003e145c107ac01001eb154103bef4000ec8c8001b2160002c7e800016df (by decide +kernel)

private theorem row180215 : Complete 180215 :=
  complete_of_check 180215 26
    0xffff55477ffd56d9fff56275ffd5a597ff57075bfd5dd96ff57e75afd61596bf58fe52fd60784bf542c12f8a03943f573e10fd4b7043e264e00fd40f003e153c127a635041ea894007aa95048efbb4103c1b0000ed818001b5ea0002d73800016c3 (by decide +kernel)

private theorem row196599 : Complete 196599 :=
  complete_of_check 196599 28
    0xffff50e77ffd4559fff51c75ffd48d97ff52a61ffd4c5d6ff53865bfd4fd86ff546613fd54304fe295e12fd52704be287e10fd4d3043e26be00fd42b003e15ac1379da8049e9944107aa41001eaac41339dc4048ec870103b5f0000edf88001b7c60002dea800016a7 (by decide +kernel)

private theorem row262135 : Complete 262135 :=
  complete_of_check 262135 24
    0xffff4e477ffd3ad9fff4f275ffd3e597ff50061ffd41d07fe2b1c17f8aab04fe2a3c12f8a3b043e272c00f85a305de75501379d70049e9324107a849001ea2e41339d8c048ec800103b5d4000edec0001ba9e0002ea08000168b (by decide +kernel)

private theorem row524279 : Complete 524279 :=
  complete_of_check 524279 25
    0x3fffd357dfff4d667ffd3751ffe424c3ff8f2707fe344c37f8eef05fe33dc13f8cdb04be32fc10f8c4f003e209c3779ce405de74001379d1c049e92b4107a82d001ea2741339d38048ec790103b5b8000ede50001ba6c000319b8000166f (by decide +kernel)

private theorem row1048567 : Complete 1048567 :=
  complete_of_check 1048567 28
    0xfffe076dfff99413ffe64947ff99092ffe63b43ff98d107fe62d4b7f98990dfe61f417f986104fe611412f9829043e603400f97f12dde5f5437797b905de5e741379781049e5d941079749001e5cb41339711048e5bd410396d9000e5af400196a100025a140001669 (by decide +kernel)

public theorem class1015 : ∀ b ∈ extensions 10 10 1015, Complete b := by
  have known : extensions 10 10 1015 = [1015,2039,4087,8183,139255,172023,188407,16375,147447,180215,196599,262135,524279,1048567] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1015
  · exact row2039
  · exact row4087
  · exact row8183
  · exact row139255
  · exact row172023
  · exact row188407
  · exact row16375
  · exact row147447
  · exact row180215
  · exact row196599
  · exact row262135
  · exact row524279
  · exact row1048567

private theorem row15 : Complete 15 :=
  complete_of_check 15 23
    0x3fff9e10fbfe78b3edf9e48fb3e7993edd9e80fb367a73ecc97edfb3006a7ec8018dfa2005c7c880139d2200327ec0035dfa000de7c8003b1d2001087e000651f0001a2740006f9e0002ba70000b598000428c000022e (by decide +kernel)

private theorem row524303 : Complete 524303 :=
  complete_of_check 524303 20
    0xffff194feffd1bcfb7f3493ecfc711fb76dca3ecdae59fb325ca7ecc00f5fb200447e88012df2200597ec00299fa000ad7c8002edf8001787c000619e00029e58000a5d200048140001087 (by decide +kernel)

private theorem row786447 : Complete 786447 :=
  complete_of_check 786447 19
    0x3fffba2ffbff393fedfcd5cfb3f1af7eddb760fb36b817ecc96b9fb300217ec800a1fa2002f7ec00245fa000987e00058d780015c5a0009b5280045758000a2520004734000106b (by decide +kernel)

private theorem row851983 : Complete 851983 :=
  complete_of_check 851983 20
    0xfffedd5feffcd53fb7f3963ecfc6a1fb76e8e3ecdade9fb325a77ecc004dfb2001a7ec002297b000835e40051d69002584a40110978001555a000999280045058000a09200046c4000104f (by decide +kernel)

private theorem row860175 : Complete 860175 :=
  complete_of_check 860175 30
    0xfffedc7dfff9c5bfbff346deff9c3ffb7f46cdedf9c23fb3f1a15ecf9983fb770745edd9c07fb36b735ecd994bfb325a05ecc9665fb3000c5ecc00157b100755e4404e5691024a4a4410d17b0007c5e40050169002514a4010ed780014e5a00097d2800449580009ed200046540001033 (by decide +kernel)

private theorem row861199 : Complete 861199 :=
  complete_of_check 861199 32
    0xfffedc0dfffb193fbff33fdeffb177fb7f465dedfb15bfb3f1f55ecfafb7793f07efeddc1ed7b76c4ffecdafa97b36be35e4db14dfb3265d5ecc995979327055e449e0d69127ad4a44a1e179101e85a440bc9291049d5e4007bd69002f94a40129178001f65a000c0128004ab58000c7120004c740001017 (by decide +kernel)

private theorem row863247 : Complete 863247 :=
  complete_of_check 863247 29
    0x3fffb6cb7ffed28feffccc77bfed21fedfd15f7b7ed1afecfc9797b3ec9cde4fc26b693f0d2feddc25d7b76d13fecdb2657b36c925e4db45d6936d875a45b7f92916f015a449f9529128be5a440dc129104f15a400ddd29004f85a000df928004ff58000e4d200051440000ffb (by decide +kernel)

private theorem row879631 : Complete 879631 :=
  complete_of_check 879631 30
    0xfffed49dfffb663fbff2ebdeffb6476bfee5cfedfd0637b7ed8adadfb957697f15eda4fc47ffb770cf5eddb60f6b76e4eda5dc56d6936e525a55ac6c2956ab21a45bab52916f5c5a44a0e5291293c5a440f8129105295a400f9d29005305a000fb9280053758000ff1200054540000fdf (by decide +kernel)

private theorem row867343 : Complete 867343 :=
  complete_of_check 867343 19
    0x3fffb6777ffed44feffcc737bfed3dfedfd10b7b7ed36fecfce817b3ecb8de4fc2bf693f0e0ca4fc3bb291f49c4a45bf15291299e4a44153129005534a0015692000539c0000fc3 (by decide +kernel)

private theorem row883727 : Complete 883727 :=
  complete_of_check 883727 22
    0xfffed2ddfffb6b7fbff2cfdeffb69b6bfee6afedfcff37b7ed9fdadfb98f697f165ca5fc5b3693f126ca4fc4b7295e99a0a47bf042956a340a45c09d2912a384a4415bd29005764a0015f52000532c0000fa7 (by decide +kernel)

private theorem row916495 : Complete 916495 :=
  complete_of_check 916495 20
    0xfffec69dfffb6effbff251deffb6d36bfee71caffb9e329ff17aca5fc5cf293f134ca77a1d0295e8ba0a47bbf429569380a45bd602912ab64a441611290058b4a0015c7200052bc0000f8b (by decide +kernel)

private theorem row1047567 : Complete 1047567 :=
  complete_of_check 1047567 21
    0x3fff9c6f7ffedc2cfffb7432ffee86caffb9ff2dff18fca7fc623297f181ca4fc4ef2dde77f0a779ea4295e7e10a47b7e829568350a45baa42912b1f4a441649290057fca0015ab2000524c0000f6f (by decide +kernel)

public theorem class15 : ∀ b ∈ extensions 10 10 15, Complete b := by
  have known : extensions 10 10 15 = [15,524303,786447,851983,860175,861199,863247,879631,867343,883727,916495,1047567] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row15
  · exact row524303
  · exact row786447
  · exact row851983
  · exact row860175
  · exact row861199
  · exact row863247
  · exact row879631
  · exact row867343
  · exact row883727
  · exact row916495
  · exact row1047567

private theorem row31 : Complete 31 :=
  complete_of_check 31 26
    0xfffe7ae3eff9ed4fb7e7bc3ecf9f0cfa3e7d83edd9f28fb367d13e8d9f7cfb326027e8c9825fa226107c88985dd22262c7e880155f220047748800adfa000e57c8003cdd20010f7e00066df0001a974000715e0002c170000b7580003d4c000024a (by decide +kernel)

private theorem row524319 : Complete 524319 :=
  complete_of_check 524319 22
    0xffff18dfeffd0a4fb7f2fc3ecfc72dfa3f1d27eddb568fb36b9d7e8dae91fb325d17e8c9761fa225df7c889799fa200527c880181fa000b47c800309f80017f7c000635e00018318000a95200048840000f1b (by decide +kernel)

private theorem row786463 : Complete 786463 :=
  complete_of_check 786463 20
    0xfffee84feffce33fb7f3033ecfc6d9fa3f1bd7eddb584fb36b887e8dae3dfb325b57e8c96f1fa225c37e8800d9fa0009f7e0005c5780016a5a0009d1280045e58000a41200047a40000eff (by decide +kernel)

private theorem row1055 : Complete 1055 :=
  complete_of_check 1055 33
    0x3fffa1e4fbfe8803edfa21cfb3e88e3e8fa28cf83e8b13edda254fb3689c3e8da2a8f8368b83ecc9ac5fa326b87e0c9cd9fa226bf7c889b19d2226db7e089cf5f02274474089d65f8020d63c008374d00219338008390c00219a2000884400020d8be000849f000219740008b9e00034d70000d8980003cdc000029e (by decide +kernel)

private theorem row525343 : Complete 525343 :=
  complete_of_check 525343 29
    0x3fffc5fffbff3e33edfcabcfb3f2267e8fc8b5f83f1e43eddb3a8fb36c1b7e8db089f836bb63ecc9a55fa3269c7e0c9cbdfa226a37c889aa9f8225ea3c08978cf8020643c008174e0020561800983c20026be00009cf0f8000c63c0002fce0000b818000ce120004e340000ee3 (by decide +kernel)

private theorem row787487 : Complete 787487 :=
  complete_of_check 787487 29
    0x3fffb9f7fbff385fedfcad8fb3f2117e8fc87df83f1eb3eddb3c4fb36c067e8db051f836bbd3ecc99e5fa326877e0c9ca1fa2268e7e0897c4f80206b1e0097e868026010a009ac0600260808009adc00027353e000334780020b5a000c5528004c058000cc520004dc40000ec7 (by decide +kernel)

private theorem row795679 : Complete 795679 :=
  complete_of_check 795679 31
    0x3fffb9dbfbff37efedfd25bfb3f20a7e8fc861f83f2575e0fc941fb770907ecdaffdfa36c0d7e0db1bd7836c687ecc99c9fa326807e0c9c85783271a5e049e7d68127c94a04a25178027a65a009f41280289b58009f7920028a94000a2dd78002045a000c3928004b958000ca920004d540000eab (by decide +kernel)

private theorem row861215 : Complete 861215 :=
  complete_of_check 861215 38
    0xfffedb9dfffc933fbff338deffc917fb7f45ededfc8fbfb3f2035ecfc7f1793f2425e0fc925fb770895eddc209fb36bf85ecdafc57936c5a5e0db185fb3266b5ecc9991793270c5e0c9c4d791278a5a449ed1291287f5e049e4568127bb4a04a21978027985a009f09280288d58009f5d20028a24000a2c178001fd5a000c1d28004b258000c8d20004ce40000e8f (by decide +kernel)

private theorem row797727 : Complete 797727 :=
  complete_of_check 797727 28
    0xfffee6ffeffcddffb7f48ffecfc9cdfa3f27a7e0fcb55783f2ce5a0fcc6dfb770ac7ecdb2b9fa36cb57e0db4cd7836d2c5a0db6716816e134a05bc5968128014a04a36968028084a00a38560028164800a3bd00029195a000e31280050d58000e85200052240000e73 (by decide +kernel)

private theorem row863263 : Complete 863263 :=
  complete_of_check 863263 38
    0xfffedabdfffcb2bfbff32adeffcb0ffb7f450dedfcaf3fb3f26c5ecfc995793f2c05a4fcc35783f2c75a0fcc51fb770a55eddc279fb36ca75ecdb2817936d1e5a4db6397836d255a0db6556916e054a45bc216816e0c4a05bc3d69127ec4a44a31568127f34a04a33168027fa4a00a34d600280f4800a3a100029125a000e15280050658000e69200051b40000e57 (by decide +kernel)

private theorem row879647 : Complete 879647 :=
  complete_of_check 879647 37
    0x3fffb50b7fff317feffcb937bff310daffcd93fb7f411dedfcc276b7f35dda5fd319693f3615a0fcda1fb770dd5eddc3596b771235a5dc5896936e595a0db9816956b220a55aae46916eb44a45bd8d6816ebb4a05bda969128404a44a50d68128474a04a529680284e4a00a54560028554800a561000297b5a000fd5280053e5800100d200050fc0000e3b (by decide +kernel)

private theorem row801823 : Complete 801823 :=
  complete_of_check 801823 18
    0xfffee61feffcda7fb7f481fecfceb9fa3f3b57e0fd009783f3fb5a0fd105283f39eca07c3fc2816fda4a04a6e928029c14800a73d00029f94a0015a12000508c0000e1f (by decide +kernel)

private theorem row867359 : Complete 867359 :=
  complete_of_check 867359 26
    0xfffed96dfffcb9bfbff315deffcb7ffb7f43bdedfcb63fb3f3a75ecfc9f7793f3ed5a4fd0cd293f3c1de0fcfd1683f43a4a0fce97291f4a34a07d2a92916fcc4a05bf4d29129a54a04a6b128029b34800a72100029f24a0015852000501c0000e03 (by decide +kernel)

private theorem row883743 : Complete 883743 :=
  complete_of_check 883743 28
    0xfffed26dfffccb3fbff2c8deffcc976bff372fedfcfd77b7f31edadfcdaf697f4c9ca5fcf5b693f4794a4fcf23683f4804a0fceb3295e9a10a47bf20281efdd0a55a8ec291702e4a05c0d52912a3f4a04a9192802a4d4800a9510002a774a00155720004fac0000de7 (by decide +kernel)

private theorem row916511 : Complete 916511 :=
  complete_of_check 916511 25
    0x3fffb18b7fff33afeffc92b7bff333daffcde72bff380ca7fcf93297f3ddca4fcf3f283f3b3ca77a1ec295e8c10a47bc10281ef190a55a4fc2916f5f0a05bdb42912abd4a04ab112802acb4800ab490002aee4a00153b20004f3c0000dcb (by decide +kernel)

private theorem row1047583 : Complete 1047583 :=
  complete_of_check 1047583 26
    0xfffe714dfffcd073fff34fcbffce3b2bff387cb7fd1c329ff42aca5fd08f293f41cca0fd0032dde7860a779ec0295e7e80a47b804281ee160a55a0f02916eb00a05baf82912b264a04acb52802b344800aced0002b504a00151f20004ecc0000daf (by decide +kernel)

public theorem class31 : ∀ b ∈ extensions 10 10 31, Complete b := by
  have known : extensions 10 10 31 = [31,524319,786463,1055,525343,787487,795679,861215,797727,863263,879647,801823,867359,883743,916511,1047583] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row31
  · exact row524319
  · exact row786463
  · exact row1055
  · exact row525343
  · exact row787487
  · exact row795679
  · exact row861215
  · exact row797727
  · exact row863263
  · exact row879647
  · exact row801823
  · exact row867359
  · exact row883743
  · exact row916511
  · exact row1047583

end LeapsInBounds.Proofs.AffineGeneralSeven
