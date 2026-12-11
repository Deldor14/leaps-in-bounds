module

public import LeapsInBounds.Proofs.AffineGeneralSeven.Witness
import Mathlib.Tactic

/-! # Relabeling certificates for six-line prefixes

Each entry records the fifteen new signs, the index of a representative
and the signed permutation carrying it to the full word. Lean checks
all relabelings as well as equality with the admissible suffix spectrum. -/

namespace LeapsInBounds.Proofs.AffineGeneralSeven

private theorem row63 : Complete 63 :=
  complete_of_check 63 24
    0xfffe7e63eff9fb4fb7e7f43ecf9fecfa3e8103c8fa078fb768023ecda024fa368173c8da094f22682c3489a0ccf22261e748898cdf22004074880091f2000fa74800459f0001b074000731e0002c870000b918000356c0000266 (by decide +kernel)

private theorem row524351 : Complete 524351 :=
  complete_of_check 524351 19
    0x3fffc61bfbff4223edfcbd4fb3f1d97e8fc781f23f1e77eddb54cfb36bab7e8daec9f236bb97c899cb0f2225ed7c88019df2000c97c0005f0e00017518000ab1200048f40000d07 (by decide +kernel)

private theorem row1087 : Complete 1087 :=
  complete_of_check 1087 34
    0xfffe8bf3effa318fb7e8cd3ecfa350fa3e8e93c8fa3dcf83e9133c0fa484fb768db3ecda388fa368f03c8da3f8f83691a3c0da4a0f2269053489a430f02692f3409a4d8f2226cd74889b89f02274b74089d81f0020eb34008684e0020f2300086a080022180000837ef000220740008d5e00035470000da5800034fc00002ba (by decide +kernel)

private theorem row525375 : Complete 525375 :=
  complete_of_check 525375 28
    0xffff178feffcf70fb7f2a83ecfc8d1fa3f23b7c8fc8a8f83f1dd3c0fc73cfb76ce33ecdb0a5fa36c307c8db07cf836baf3c0dae84f2266993c099754f2226a03c089770f00204f38008120600261608009b1400027433c0002c4e0000aa18000cfd20004ea40000ceb (by decide +kernel)

private theorem row3135 : Complete 3135 :=
  complete_of_check 3135 34
    0xfffe99f3effa698fb7e9ad3ecfa6d0fa3e9c93c8fa75cf83e9f33c0fa804e03ea1d3edda6ecfb369c23e8da740f2369de3e0da7e8f036a08380da890f2269e53489a7b0f026a0f3409a858e026a2b3009a8c8e006100300186d8800622600018426e0020f9300086bc800221f000083b6e0003d270000d778000348c00002f2 (by decide +kernel)

private theorem row527423 : Complete 527423 :=
  complete_of_check 527423 31
    0x3fffc5c7fbff3d53edfca68fb3f2a47e8fc8c4f23f2233e0fc758f03f1c8380fc704fb76cd53ecdb37dfa36c263c8db060f836ba83c0dae68e036b933c899a48f0265ce3809971ce00603a1801989020066d300019d44e0020411800987420026cc00009d28e0000a318000ef520004dec0000ccf (by decide +kernel)

private theorem row535615 : Complete 535615 :=
  complete_of_check 535615 29
    0x3fffc5abfbff4cefedfd2fdfb3f29d7e8fcaadf23f2b27e0fcbe1f03f2ff780fcd31603f3457eddc321fb36cd87e8db399f236ced7e0db559f036d5d780db7356036dc65805b9112016f475801af342006c3d0001b1f0600282b4800a411000292e58000ed920004d7c0000cb3 (by decide +kernel)

private theorem row797759 : Complete 797759 :=
  complete_of_check 797759 29
    0x3fffb9a3fbff370fedfd223fb3f28f7e8fca59f83f2f15e0fcba9683f330580fccf9fb770c17ecdb329fa36cd17e0db53d7836d485a0db6c56036dbf5a05b8a12816f2b5805b8f52016f405801af182006c360001b1d460028244800a3f5000292758000ebd20004d0c0000c97 (by decide +kernel)

private theorem row863295 : Complete 863295 :=
  complete_of_check 863295 37
    0x3fffb6937fff3f7feffcc8f7bff3f0fedfd1277b7f3e9fecfca217b3f2815e4fcb71693f3225e0fcb8d683f329580fccddfb770ba5eddc2cdfb36cc35ecdb2f17936d3a5a4db68d7836d415a0db6a96036db85a45b8692916f1d5a05b8852816f245805b8bd2016f325801b8d92006f394001bd55600281d4800a3d9000292058000ea120004c9c0000c7b (by decide +kernel)

private theorem row879679 : Complete 879679 :=
  complete_of_check 879679 36
    0xfffed3bdfffd0f7fbff2dddeffd0db6bff47cfedfd02b7b7f42fdadfd1d7697f4cd5a4fcdbd683f376580fcdf5fb770eb5eddc3916b7712a5a5dc5a56936e675a0db9b96036e755a55aca42956ac01a45bb092916f715a05bb252816f785805bb412016f7f5801bb5d2006f864001bec1600285c4800a57d00029825800102920004c2c0000c5f (by decide +kernel)

private theorem row539711 : Complete 539711 :=
  complete_of_check 539711 19
    0x3fffc58ffbff4c7fedfd321fb3f3d87e8fcf7df23f3e67e0fd095f03f42c780fd1c9603f46b480fc67f201f1140805c02d2006d010001b5c420029e44000a83920004bbc0000c43 (by decide +kernel)

private theorem row801855 : Complete 801855 :=
  complete_of_check 801855 21
    0x3fffb96bfbff362fedfd1ebfb3f3ca7e8fcf45f83f41e5e0fd05d683f4564a0fc973603f464480fc7cf281f1060807c4342816fef4805c0112006cfa0001b5a820029dd4000a81d20004b4c0000c27 (by decide +kernel)

private theorem row867391 : Complete 867391 :=
  complete_of_check 867391 28
    0xfffed8fdfffd04ffbff30edeffd033fb7f434dedfd017fb3f3c35ecfcef1793f4095a4fd121293f286de0fd041683f44f4a0fc9ab603f45d480fc807291f4a60a07d2c5201f4b84a45bf852816fe84805bfd92006ffd4001c06520029d64000a80120004adc0000c0b (by decide +kernel)

private theorem row883775 : Complete 883775 :=
  complete_of_check 883775 30
    0xfffed1fdfffd14bfbff2c1deffd12f6bff48afedfcfbb7b7f444dadfd20f697f4bdca5fca6f693f4874a4fca37683f48e4a0fc9c7603f495480fc823295e9a80a47bf3c281efe40807bfc82956a420a45c0c4281703c4805c10d200704a4001c1502002a5b4000a9f920004a6c0000bef (by decide +kernel)

private theorem row916543 : Complete 916543 :=
  complete_of_check 916543 26
    0xfffec5bdfffd183fbff243deffd1676bff491caffcadf29ff2b0ca5fcaa7293f294ca0fc9e3203f216ca77a208295e8c80a47bc2c281ef200807bcb829569460a45bd982816f740805bdec2006f890001be5c2002ad94000abd5200049fc0000bd3 (by decide +kernel)

private theorem row1047615 : Complete 1047615 :=
  complete_of_check 1047615 27
    0x3fff9c377fff467cfffce5f2fff358caffcc132dff34aca7fcbf7297f2f6ca4fcbbf283f2d3c80fc9572dde78d0a779edc295e7ef0a47b820281ee1d0807b8ac29568430a45badc2816ec50805bb302006eda0001bba02002b424000ad5d2000498c0000bb7 (by decide +kernel)

public theorem class63 : ∀ b ∈ extensions 10 10 63, Complete b := by
  have known : extensions 10 10 63 = [63,524351,1087,525375,3135,527423,535615,797759,863295,879679,539711,801855,867391,883775,916543,1047615] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row63
  · exact row524351
  · exact row1087
  · exact row525375
  · exact row3135
  · exact row527423
  · exact row535615
  · exact row797759
  · exact row863295
  · exact row879679
  · exact row539711
  · exact row801855
  · exact row867391
  · exact row883775
  · exact row916543
  · exact row1047615

private theorem row191 : Complete 191 :=
  complete_of_check 191 27
    0x3fffb7fcfbfee063cffb86cfb7ee0d3cdfb888f27ee303c8fb8dcfb76e143cddb8a4f276e3e3c8daf1df266e453499b930f226bce7489af55f222625748898e9f22003974880075f20010174800475f0001b77400074de0002cf70000bad80002cac0000592 (by decide +kernel)

private theorem row524479 : Complete 524479 :=
  complete_of_check 524479 21
    0x3fffc503fbff41b3cffcffcfb7f2ee3cdfcb48f27f2543c8fc7b9fb76d4c3cddb4c0f276c6c3c8daf01f26671e3c899c94f2225f47c8801b9f2000d07c0005b8e00016018000acd200049640000abb (by decide +kernel)

private theorem row1215 : Complete 1215 :=
  complete_of_check 1215 35
    0x3fffbc08fbfef093cffbc78fb7ef103cdfbc94f27ef333c8fbce8f03ef563eddbc5cf376f2c3c9dbd04f236c377c0db1d9f266f483499bd3cf226c3e7489b115f026c7d7409b211f2226d474889ba5f02275274089d9df002107340086f4e00210e30008710800222d00008656f000227740008f1e00035b70000b7f80002c3c00005e6 (by decide +kernel)

private theorem row525503 : Complete 525503 :=
  complete_of_check 525503 28
    0xffff139feffcf38f3ff3b23edfca4cf37f2773c9fc854f23f21c3c0fc6e8fb76cce3cddb2c8f276c0a3c8db044f036b8c3c9999f4f2266843c0996e4f22268b3c089700f002033380080b0600262b08009b6800027583c000270e00009518000d19200048ac0000a9f (by decide +kernel)

private theorem row3263 : Complete 3263 :=
  complete_of_check 3263 35
    0x3fffbf18fbfefcd3cffbf88fb7efd43cdfbfa4f27eff73c8fbff8f03f01a380fc084fb76fdb3cddbfc0f2770053c8db3edf036d6b780db789f26700c3499c04cf226d027489b425f026d727409b5e5e026de97009b7c1e00611c30018748800623b000186fee0021153000872c80022340000868ee0003d970000b6380002bcc000061e (by decide +kernel)

private theorem row527551 : Complete 527551 :=
  complete_of_check 527551 31
    0x3fffc4cbfbff3c73cffceacfb7f28c3cdfc9c0f27f2073c8fc838f03f1b3380fc6b0fb76cc73cddb2acf276bfc3c8db00cf036b85380dadf8f26666f3c8999d8f0265b2380996ace00601e180198e420066e800019d98e002025180098c820026e100009d7ce00008e18000f2d2000483c0000a83 (by decide +kernel)

private theorem row19647 : Complete 19647 :=
  complete_of_check 19647 42
    0xffff49d3effd290f3ff4a578ffc3f7fb7f4ab3cdfd2c8e37f104fc9fd2e4e27f10bf81fc44be03f119feddc401f37710778ddc519f27710e789dc535e077151f80dba61f2671157499c471e2671547099ba57e06719a7019ba73e026e9f7009ba99e0461313011849e8046120801190abe00612a3001878080061d680018b5ee00212330008764800224200008aeee00042d70000b4780002b5c0000a7e (by decide +kernel)

private theorem row543935 : Complete 543935 :=
  complete_of_check 543935 38
    0xffff0f3feffcf00f3ff3a438ffce74fb7f2853cdfc9a4e37f25b3c9fc800e27f1f2381fc678e03f1a53eddb300f376ca438ddb258f276bf5389daf9ce076b70380daddcf26666838999968e06659d38099690e0460091811993820466fd00119dece0060101801991c20066f600019dd0e0020171800990020026ef00009db4e00008718001099200047cc0000a4b (by decide +kernel)

private theorem row535743 : Complete 535743 :=
  complete_of_check 535743 28
    0xffff12bfeffd1d1f3ff47b7edfd209f37f4897c9fd241f23f2b97c0fcc19e03f35a580fcd4dfb770be3cddc2a4f27708d3c8db3d1f036d64780db76d6036dd45805b92d2016f4e5801af502006c440001b20c60028324800a42d000293558000f112000475c0000a2f (by decide +kernel)

private theorem row552127 : Complete 552127 :=
  complete_of_check 552127 38
    0xffff0e5feffd0b9f3ff43578ffd0f1fb7f4437cdfd129e37f4517c9fd161e27f45f781fd199607f46d780fce65603f3927eddc2dcf3770a238ddc250f277086389dc1e0e077071181dc64de036e91580dba296056b610815ac186016efa4805bea56046b680811ac340046b141801af6c2006c4b0001b22860028714800a5d100029975800107d200046ec0000a13 (by decide +kernel)

private theorem row617663 : Complete 617663 :=
  complete_of_check 617663 37
    0x3fffc2d3fbff3e87cffcfbde3ff3f658ffcff5fb7f4047cdfd02de37f41258dfd065617f420581fd09d603f38b7eddc3a0f3770da38ddc330637713f585dc615607718c580dba0d6156b4c0855aba86056b530815abc46016eec4805be6d6046b5a0811abe00046aff1801bbcd2006fa24001bef9600286a4800a5b50002990580010612000467c00009f7 (by decide +kernel)

private theorem row879807 : Complete 879807 :=
  complete_of_check 879807 42
    0xfffecbddfffce6dfbff282deffce896bff3a958ffcec1fb7f3bddedfcef96b7f3c558dfcf31697f3d3585fcf69607f3e1580fce11fb770f95eddc3c96b7713158ddc4e16977170585dc5dd607717e580db9f16956b300a55ab1c6156b370855ab386056b3e0815ab546016ede4805be356046b450811ab700046ae31801bb952006f944001bedd60028634800a5990002989580010452000460c00009db (by decide +kernel)

private theorem row539839 : Complete 539839 :=
  complete_of_check 539839 19
    0x3fffc493fbff35c7cffcd8dfb7f36a7cdfcdc5f27f3787c8fcdfdf03f386780fce35603f394480fc69b201f11b0805c0492006d080001b5e020029eb4000a8552000459c00009bf (by decide +kernel)

private theorem row556223 : Complete 556223 :=
  complete_of_check 556223 27
    0x3fffc35ffbff3087cffcc3de3ff3167edfcc75f37f32478dfccadf27f332789fcce5e07f340581fcd1d207f1c2f80fcd39603f355480fc6b7205ea180807c0702056a960805c1992046a9d0011aa902006d0f0001b5fc2002a704000aa4d2000452c00009a3 (by decide +kernel)

private theorem row621759 : Complete 621759 :=
  complete_of_check 621759 29
    0x3fffc27ffbff2bb7cffcb09e3ff2c958ffcb41fb7f2d77cdfcb79e37f2e558dfcbb1617f2f3485fc75f607f2fa481fc727603f301480fc6d3215e9ee0817a7f0201f0150855a9cc2056a7a0805c1612046a810011aa20200705f4001c1b52002a694000aa31200044bc0000987 (by decide +kernel)

private theorem row883903 : Complete 883903 :=
  complete_of_check 883903 34
    0xfffeca1dfffc965fbff266deffc99d6bff26e58ffc9d5fb7f27c5edfca0d6b7f28a58dfca45697f2984a5fca8b617f2a6485fc8cb607f2ad481fc893603f2b4480fc83f295e9af0857a710205e9d20807bfe42956a490855a9402056a570805c1182046a5e0011a99420070514001c16c2002a624000aa152000444c000096b (by decide +kernel)

private theorem row654527 : Complete 654527 :=
  complete_of_check 654527 25
    0x3fffc20ffbff23d7cffc911e3ff24b58ffc94923ff1ecc87fc797217f1dec81fc743203f1bbc877a2b0215e90e0817a470201ef510855a5dc205697e0805beb020469850011a6302006fb30001bee82002ae74000ac0d200043dc000094f (by decide +kernel)

private theorem row916671 : Complete 916671 :=
  complete_of_check 916671 32
    0xfffebf2dfffc7c1fbff1fddeffc7f96bff2054affc83163ff21348ffc86929ff221487fc8a1297f22f485fc8e7207f22bc80fc87729de8890877a278295e8cf0857a390205e8f20807bcd4295694d0855a550205695b0805be0820469620011a5a42006f900001be782002ae04000abf12000436c0000933 (by decide +kernel)

private theorem row1047743 : Complete 1047743 :=
  complete_of_check 1047743 32
    0xfffe665dfffc6713fff1a34bffc6a92bff1b148ffc6e12dff1bf4a7fc71921ff1cd4a5fc751217f1db481fc789203f1e94b779e5029de7be08779f4c295e7f60857a02c205e8190807b8c8295684a0855a14420568580805bb4c204685f0011a1982006ee10001bbbc2002b494000ad79200042fc0000917 (by decide +kernel)

public theorem class191 : ∀ b ∈ extensions 10 10 191, Complete b := by
  have known : extensions 10 10 191 = [191,524479,1215,525503,3263,527551,19647,543935,535743,552127,617663,879807,539839,556223,621759,883903,654527,916671,1047743] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row191
  · exact row524479
  · exact row1215
  · exact row525503
  · exact row3263
  · exact row527551
  · exact row19647
  · exact row543935
  · exact row535743
  · exact row552127
  · exact row617663
  · exact row879807
  · exact row539839
  · exact row556223
  · exact row621759
  · exact row883903
  · exact row654527
  · exact row916671
  · exact row1047743

private theorem row127 : Complete 127 :=
  complete_of_check 127 16
    0xfffe83a3effa104fb7e8483ecfa13cfa3e8563c8fa174d23e864348ba1acd22687234889905d22001674800491d0001da700008df8000222c0000282 (by decide +kernel)

private theorem row1151 : Complete 1151 :=
  complete_of_check 1151 24
    0xfffe93d3effa510fb7e94b3ecfa548fa3e9593c8fa580d23e9673e0fa5f0f03e983340fa628d22e96e340ba644d2269753409a660d2226f074089db9d0022b930008b00800234c0000839ad000243700008c3800021bc00002d6 (by decide +kernel)

private theorem row3199 : Complete 3199 :=
  complete_of_check 3199 27
    0x3fffa8e4fbfea403edfa91cfb3ea4e3e8fa954f23ea5c348fa98cf83ea783c0fa9fcd03ea86380faa6cc03eaa2348ba9a8d02ea8d300baaa4d226a713409aa50c026ab030018b38800635a00018442c0022c720008d4c00020f4b00008a78000214c000030e (by decide +kernel)

private theorem row7295 : Complete 7295 :=
  complete_of_check 7295 25
    0x3fffaadcfbfeabe3edfab14fb3eacc3e8fab4cf23eada348fab84f83eaef3c0fabd8d03eafd380fac2cc03eb12200f9befd22eae8340bac10c02eb19200b9de7800e42c0003849680063d80001845e80023d1000083ee800020dc000032a (by decide +kernel)

private theorem row15487 : Complete 15487 :=
  complete_of_check 15487 19
    0x3fffac80fbfeb273edfacb8fb3eb353e8facf0f23eb43348fad28f83eb513c0fad60d03eb5f380fad98c03eb6d200f9933003e00ac00784ce000e12c8001847a000210280000346 (by decide +kernel)

private theorem row539775 : Complete 539775 :=
  complete_of_check 539775 18
    0xffff15cfeffc575fb7f1647ecfc5adfa3f1727c8fc5e5f83f1807c0fc61de03f18e580fc1cb203eb71c00f967b201f1530007c664000ee9e0001b7a00002a2a4000081b (by decide +kernel)

private theorem row801919 : Complete 801919 :=
  complete_of_check 801919 19
    0x3fffb94ffbff11e7edfc495fb3f12c7e8fc4cdf83f13a5e0fc337683f095ca0fb25f603f079c80fafa3003e65bca07c514201f14c0007c53d000ee970001b7840002a23400007ff (by decide +kernel)

private theorem row867455 : Complete 867455 :=
  complete_of_check 867455 25
    0x3fffb6237fff0ca7effc3457bff0d87edfc37d7b7f0e67ecfc3b57b3f0f7de4fc3a7693f0b8ca4fb307783f0dbda0fc28f283eca5d80fc21f203ebf6c00f99a7291f0fb4a07c409201f1094007c441000f1174001c0810002a1c400007e3 (by decide +kernel)

private theorem row883839 : Complete 883839 :=
  complete_of_check 883839 26
    0xfffed18dfffc249fbff0995effc2816bff0a77edfc2b97b7f0b55adfc2f1697f0c6ca5fb35b693f0bfca4fb323683f0aaca0fb2b3603f08ec80faff7003e670ca57a6d8291efd60a07bfac201f0000007c01c000f00e0001c1880002a9a400007c7 (by decide +kernel)

private theorem row916607 : Complete 916607 :=
  complete_of_check 916607 22
    0xfffec54dfffc1d9fbff07d5effc2116bff08b4affb3cb29fecebca5fb393293eccfca0fb2cf203ec0bc00f99fb29de8900a57a358291ef120a07bc9c201ef3c0007bd0c000ef4a0001be940002b0a400007ab (by decide +kernel)

private theorem row1047679 : Complete 1047679 :=
  complete_of_check 1047679 23
    0x3fff9c1b7fff06f4fffba3f2ffedd9caffb58b2dfedcbca7fb56f297ed54ca4fb537283ed31c80fb1b7003e71fcb779e6c29de7c50a579ff4291ee0f0a07b890201ee390007b900000ee470001bbd80002b654000078f (by decide +kernel)

public theorem class127 : ∀ b ∈ extensions 10 10 127, Complete b := by
  have known : extensions 10 10 127 = [127,1151,3199,7295,15487,539775,801919,867455,883839,916607,1047679] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row127
  · exact row1151
  · exact row3199
  · exact row7295
  · exact row15487
  · exact row539775
  · exact row801919
  · exact row867455
  · exact row883839
  · exact row916607
  · exact row1047679

private theorem row255 : Complete 255 :=
  complete_of_check 255 20
    0xfffeeae3effbad4f3feec33edfbaf0f37eeca3c9fbb44d27eedf3c8fbb60d23eee6349bbbb4d22eef43499bbecd226bdc74889921d22000f748004add0001e17000073b80001b2c00005ca (by decide +kernel)

private theorem row1279 : Complete 1279 :=
  complete_of_check 1279 27
    0x3fffbd74fbfef643cffbdc8fb7ef6b3cdfbde4f27ef80349fbe38f23ef87348fbe54f03efb1340fbee0d26ef9c348bbe8cd02efbf3499bea8d226c4c7409b22dd2226f774089dd5d0022d530008b70800236100008672d0001d5f000071f80001abc0000602 (by decide +kernel)

private theorem row3327 : Complete 3327 :=
  complete_of_check 3327 30
    0xffff0283effc0bcf3ff0307edfc0d8f37f03d3c9fc110d27f0457c8fc12cd23f0523c0fc14dd03f05a780fc185c03ed0df49bc164d22f060340bc1b8c02ed7df499c19cd226d107409b601c026df770018ba880062e08001871ac0022e320008da000021aab000070380001a4c000063a (by decide +kernel)

private theorem row19711 : Complete 19711 :=
  complete_of_check 19711 35
    0x3fffbf01fbfefc77cffbf39e3fefd57edfbf71f37efe378dfbfa9f27eff1749fbfe1e27efff709fb3e3e07f006701fb3ffe03f00d700fb41bd26f014709bb5a3c06ed6ff00bb5dbd26701b7099b77fc066de6f009b7b7c046119a011844a00463d6f001873e80061c880018b7ac002238a00088c600022c2b00006e7800019dc0000607 (by decide +kernel)

private theorem row7423 : Complete 7423 :=
  complete_of_check 7423 27
    0x3fffbd5dfbfef5e7cffbd95fb7ef6c7cdfbdcdf27ef7a749fbe05f23ef88748fbe3df03ef96740fbe75e03efa4700fb127803e6f4f49bbeadd22efb2740bbee5c02ec88e00b9dcb800e2d28003876e80062d980018736800235e800086c68000196c00005eb (by decide +kernel)

private theorem row23807 : Complete 23807 :=
  complete_of_check 23807 35
    0x3fffbbf1fbfef037cffbc29e3fef117edfbc61f37ef1f78dfbc99f27ef2d749fbcd1e27ef3b709fb0d3e07ef42701fb0ef807e6d1f80fbd25c03ec42e00f9b9bd26ef50709bb1cfc06ec7ae01b9d3fc02ec81e00b9d93804e10480138893800e1ba800388e7804610b80118d6380061c180018b96800222a80008b26800018fc00005cf (by decide +kernel)

private theorem row15615 : Complete 15615 :=
  complete_of_check 15615 20
    0xfffeea87effbabdf3feeb67edfbaf5f37eec47c9fbb2dd27eed27c8fbb65d23eee07c0fbb9dd03eeee780fbbd5c03ebd9e00f9917003e011c00784a3000e1e28001875200021b8800005b3 (by decide +kernel)

private theorem row539903 : Complete 539903 :=
  complete_of_check 539903 18
    0xfffee4d7effb951f3fee5b7edfb989f37ee697c9fb9c1f23ee777c0fb9f9e03ee85580fba31203eb78c00f9697201ee934007ba69000eea50001b7bc0002a3140000597 (by decide +kernel)

private theorem row31999 : Complete 31999 :=
  complete_of_check 31999 27
    0x3fffb7e5fbfee007cffb81de3fee0e7edfb855f37ee1c78dfb88df27ee2a749fb8c5e27ee38709faf13e07ee3f701faf2f807e622c01f80efe03ee46700faf4b803e637c00f807f005e0fec007846b004e1b4c003874300462ccc0018bb200022d08000057b (by decide +kernel)

private theorem row556287 : Complete 556287 :=
  complete_of_check 556287 27
    0x3fffb609fbfed897cffb641e3fed977edfb679f37eda578dfb6b1f27edb3789fb6e9e07edc1581fb721207eb94c01f9723e03edcf580fb759203eb7fc00f96b3205ea1f0017a898201eddd4007b791004ea2d0003b7ad0046aab0001b7d80002aaf4000055f (by decide +kernel)

private theorem row621823 : Complete 621823 :=
  complete_of_check 621823 28
    0xfffed127effb465f3fed2078ffb49d63fed2e7edfb4d5f37ed3c78dfb50d637ed4a585fb545217eba9d81fb561207eb9bc01f973f603ed5f480fae1b003e5b3c857a7d4205ea030017a828201ed664007b5b5004ea110003b5d10046a8f0001b5ed0002aa840000543 (by decide +kernel)

private theorem row883967 : Complete 883967 :=
  complete_of_check 883967 32
    0xfffec93dfffb251fbfec9b5effb2896bfeca958ffb2c1fb7ecb75edfb2f96b7ecc558dfb331697ecd34a5fb377617ece1485fb09f607ece8481fb067007e693d80fb3bd203ec04c00f99df295e9bd0857a72c205e9d90017a780201ecf64007b3f5004e9e70003b4110046a6c0001b42d0002aa140000527 (by decide +kernel)

private theorem row654591 : Complete 654591 :=
  complete_of_check 654591 24
    0xfffec4e7effb155f3fec5c78ffb18d63fec6a48ffaefb21febb7c85faec3207eba2c01f975b203eb8dc00f96eb21de8b30857a454205e9230017a4a8201ec714007b1e1004e9310003b1fd00469930001b2190002b184000050b (by decide +kernel)

private theorem row916735 : Complete 916735 :=
  complete_of_check 916735 30
    0xfffebe4dfffaf95fbfebec5effafcd6bfebfa4affb00563fec0848ffb03d29fec16487fb075297ec24485fb0bb207ec20c01f9a6b203ec12c00f9a1729de8970877a294295e8dd0857a3ac205e8f90017a400201ec324007b0e5004e9070003b10100469700001b11d0002b11400004ef (by decide +kernel)

private theorem row1047807 : Complete 1047807 :=
  complete_of_check 1047807 30
    0xfffe657dfffadb93ffeb754bffadf12bfeb8348ffae292dfeb914a7fae6121feb9f4a5fae99217ebad481faed1007e72dc80faeed003e726cb779e8829de7cc08779f68295e8040857a048205e8200017a09c201ebc24007af25004e82e0003af41004686d0001af5d0002b6c400004d3 (by decide +kernel)

public theorem class255 : ∀ b ∈ extensions 10 10 255, Complete b := by
  have known : extensions 10 10 255 = [255,1279,3327,19711,7423,23807,15615,539903,31999,556287,621823,883967,654591,916735,1047807] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row255
  · exact row1279
  · exact row3327
  · exact row19711
  · exact row7423
  · exact row23807
  · exact row15615
  · exact row539903
  · exact row31999
  · exact row556287
  · exact row621823
  · exact row883967
  · exact row654591
  · exact row916735
  · exact row1047807

private theorem row511 : Complete 511 :=
  complete_of_check 511 19
    0x3fffac69fbfeb217cffaca1d3feb2f74bfacd9d27eb3d748fad11d2eeb4b749bad49d22eb597499ad81d226b677488993dd220008748004c9d000126f000046380000fcc000032f (by decide +kernel)

private theorem row1535 : Complete 1535 :=
  complete_of_check 1535 25
    0x3fffaac5fbfeab87cffaafdd3feac674bfab35d27ead4748fab6dd03eae274bbaba5d26eaf0748babddd02eafe7499ac15d226b0c7409ac4dd2226fe74089df1d002429b0008f5680023ce8000884ed00011ff000044780000f5c0000313 (by decide +kernel)

private theorem row3583 : Complete 3583 :=
  complete_of_check 3583 27
    0x3fffa8cdfbfea3a7cffa905d3fea4874bfa93dd27ea56748fa975d03ea64700fa9add2eea72749ba9e5d22ea80740baa1dc02ea8e7499aa55d226a9c7409aa8dc026aaa70018b2e80062c4800188bec002357a0008d42000221ab000042b80000eec00002f7 (by decide +kernel)

private theorem row19967 : Complete 19967 :=
  complete_of_check 19967 34
    0xfffe9997effa681f3fe9a774ffa6b9e3fe9b570ffa6f1d2fe9c370bfa729d27e9d1709fa761c07e9df700fa799d2ee9ed70bba7d1d26e9fb709ba809c06ea09700ba841d266a177099a879c066a257009a8b1c0460fda01183da00463cff00186ce80061ac80018d8ec002223a0008872000234eb000040f80000e7c00002db (by decide +kernel)

private theorem row7679 : Complete 7679 :=
  complete_of_check 7679 24
    0xfffe9377effa4f9f3fe94574ffa531d2fe953749fa569d23e961740fa5a1c03e96f600f9bb7d2ee976749ba5f5d22e984740ba62dc02e992600b9daf800e2b68003891280062bd800188da80023498000888680000e0c00002bf (by decide +kernel)

private theorem row24063 : Complete 24063 :=
  complete_of_check 24063 34
    0xfffe8b97effa301f3fe8c774ffa339e3fe8d570ffa371d2fe8e370bfa3a9d27e8f1709fa3e1c07e8ff601f9b2bc03e906600f9b7fd2ee90d70bba451d26e91b709ba489c06e929601b9d23c02e930600b9d77804e0e880138877800e19e800388cb80460ef80118d4780061a580018daa800221580008d5680000d9c00002a3 (by decide +kernel)

private theorem row56831 : Complete 56831 :=
  complete_of_check 56831 33
    0x3fffa1cdfbfe87a7cffa205d3fe88878ffa23dc3fe89660ff9abbd2fe89d70bfa29182fe6b5e03f9af3807e6c3e00f9b63d2ee8ab70bba2c982ee733e03b9ceb806e741e00b9d5b80ce0d38033883f804e0da8013885b800e190800388af80460e180118d2b800619780018d7f800220e80008f4e80000d2c0000287 (by decide +kernel)

private theorem row15871 : Complete 15871 :=
  complete_of_check 15871 16
    0xfffe8347effa0edf3fe84274ffa125d2fe850749fa15dd23e85e740fa195c03e86c600f98fb003e018c0078487000e1d7c00188f600022288000026b (by decide +kernel)

private theorem row32255 : Complete 32255 :=
  complete_of_check 32255 24
    0xfffe7e07eff9f9df3fe7ee74ff9fd5e3fe7fc70ffa00dd2fe80a70bfa045d27e818709fa07dc07e826601f986f007e042f00fa0b5803e630c00f809b005e0f7c007844f004e1adc003872700462c5c0018b87000235c8000024f (by decide +kernel)

private theorem row65023 : Complete 65023 :=
  complete_of_check 65023 26
    0xfffe7a87eff9ebdf3fe7b674ff9ef5e3fe7c470ff9f2d83fe5fff4bf9f49c2fe7d960bf981b80fe60dc03f815f807e614c01f8127803e629c00f80b700de0e2c01783c3001e10cc0338663004e1a6c003870b00462bec0018b6b00023da80000233 (by decide +kernel)

private theorem row130559 : Complete 130559 :=
  complete_of_check 130559 23
    0x3fff9df9fbfe7857cff9e31d3fe79378ff9e69c3fe7a160ff97e303fe06cc07f819700fe05ec01f8143003e034c077835300de0dbc01783a7001e105c0338647004e19fc00386ef00462b7c0018b4f000242e80000217 (by decide +kernel)

private theorem row654847 : Complete 654847 :=
  complete_of_check 654847 24
    0xfffe7007eff9c1df3fe70e78ff9c5563fe71c48ff9c8d03fe5f2c87f9ca901fe5ebc03f9793007e5ddc00f970721de73140779ce100de73f40179d19001e74d40339d51004e75b40039d89004676940019dc10002777400001fb (by decide +kernel)

private theorem row916991 : Complete 916991 :=
  complete_of_check 916991 28
    0xfffe6515fff9961fbfe65f5eff99996bfe66d4aff99d163fe67b48ff9a0903fe6894a7f9a4121fe697407f9a7900fe6a8c01f9a87003e68cca779ab121de6b340779ae900de6c140179b21001e6cf40339b59004e6dd40039b9100466eb40019bc900026f9400001df (by decide +kernel)

private theorem row1048063 : Complete 1048063 :=
  complete_of_check 1048063 28
    0xfffe59adfff966d3ffe5a24bff96a52bfe5b048ff96dd03fe5be4b7f971529fe5cc487f974d01fe5da403f9785007e5e8400f97bd2dde5f64a7797f521de6044077982d00de61240179865001e6204033989d004e62e400398d5004663c4001990d000264a400001c3 (by decide +kernel)

public theorem class511 : ∀ b ∈ extensions 10 10 511, Complete b := by
  have known : extensions 10 10 511 = [511,1535,3583,19967,7679,24063,56831,15871,32255,65023,130559,654847,916991,1048063] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row511
  · exact row1535
  · exact row3583
  · exact row19967
  · exact row7679
  · exact row24063
  · exact row56831
  · exact row15871
  · exact row32255
  · exact row65023
  · exact row130559
  · exact row654847
  · exact row916991
  · exact row1048063

private theorem row1023 : Complete 1023 :=
  complete_of_check 1023 21
    0x3fff964bdffe584f5ff95bfd3fe54cf5bf94a7d2fe4f1f49f9277d23e434f5bb8f83d2ee370f49b8bcbd22e24af49987a3d226139f48881d7d220005f4800033d000013f0000087800003dc00001a7 (by decide +kernel)

private theorem row2047 : Complete 2047 :=
  complete_of_check 2047 27
    0x3fff95fddffe58bf5ff95dbd3fe553f5bf94c3d2fe4f8f49f9293d23e43bf40f910bd6ee3e7f4bb8ddfd26e2f9f48b8947d02e258f49987bfd226140f409851fd22207cf408820fd00208af000824780020a6c000835fd00001af00000a38000044c000018b (by decide +kernel)

private theorem row4095 : Complete 4095 :=
  complete_of_check 4095 29
    0x3fff95a9dffe57175ff95f7d3fe55af5bf94dfd2fe4fff49f92afd23e449f40f9143c03e457f5bb8fbbd2ee37ef49b8c03d22e25ff40b899bc02e26df49987dbd22614ef4098557c02615cf001858f8006178c0018653c002098e00082b700020def00000bf800004bc000016f (by decide +kernel)

private theorem row20479 : Complete 20479 :=
  complete_of_check 20479 35
    0x3fff951ddffe54e75ff9555d3fe561f0ff95a3d6fe53ef4bf941bc2fe50df49f92cbc27e4b9f01f9303c03e45ef5bb8fd7d2ee385f0bb8e33d26e307f09b8c3bc06e315f00b89d3d2661fdf0998813c06620bf00985abc0460cca01183160046212f00185c7800617fc001866fc00209fe00082d300020e5f00000db8000052c0000153 (by decide +kernel)

private theorem row8191 : Complete 8191 :=
  complete_of_check 8191 26
    0xfffe52477ff94add7fe53274ff94e5d6fe545f4bf9453d27e4c7f48f9197d03e46cf00f91cf803e481f5bb8ff3d2ee393f49b8c73d22e27bf40b8a0bc02e289e00b8a5f800e29ec0038aeb8006186c001868b80020bbc00083b38000059c0000137 (by decide +kernel)

private theorem row24575 : Complete 24575 :=
  complete_of_check 24575 35
    0x3fff93b1dffe4f375ff93e9d3fe50170ff9421d6fe50f74bf946fc2fe522f49f933bc27e4d5f01f9373807e4e3f00f91eb803e488f5bb900fd2ee39af0bb8e87d26e323f09b8cabc06e331e01b8ce3c02e290e00b8a97804e0b780138d37800e18280038b0780460be80118867800618dc00186a780020c2c00083cf8000060c000011b (by decide +kernel)

private theorem row57343 : Complete 57343 :=
  complete_of_check 57343 34
    0xfffe49877ff927dd7fe4a674ff92b5c3fe4b460ff92edd6fe4c274bf9325c2fe4d060bf935d80fe4de601f93ab803e48ff5bb902bd2ee3a8f0bb8ebf82ee3b6e03b8ef7806e33fe00b8ab380ce0a280338f4b804e0a980138d53800e17480038b2380460b080118883800617b800186c380020c9c00083eb8000067c00000ff (by decide +kernel)

private theorem row188415 : Complete 188415 :=
  complete_of_check 188415 39
    0x3fff90bddffe43667ff90f5d7fe44465ff912d87fe45260ff9165d6fe46065bf919d86fe46e60bf91d584fe47c603f920d807e48a600f925bd6ee411e5bb906386ee41fe0bb8f1384ee426e03b8f2f806e346e00b8acf84ce086813390b780ce08d80338f67804e09480138d6f800e15f80038b3f804609b8011889f800616d800186df80020d0c0008407800006ec00000e3 (by decide +kernel)

private theorem row16383 : Complete 16383 :=
  complete_of_check 16383 17
    0x3fff8f6ddffe3e275ff8fa5d3fe3f075bf8fddd2fe3fe749f9015d23e40c740f904dc03e41a600f9085003e088c00790a1000e2d6c00186fb0002108c00000c7 (by decide +kernel)

private theorem row32767 : Complete 32767 :=
  complete_of_check 32767 24
    0xfffe36b77ff8dc9d7fe37974ff8e01c3fe38775bf8e39d2fe39570bf8e71d27e3a3709f8ea9c07e3b1601f8ee1007e0a4f00f8efd803e3c6400f823f005e3cd40078f51004e362c0038b77004622ec0018717000210fc00000ab (by decide +kernel)

private theorem row65535 : Complete 65535 :=
  complete_of_check 65535 26
    0xfffe2ed77ff8bd1d7fe2fb74ff8c09c3fe30960ff8c41d6fe31774bf8c79c2fe32560bf8cb180fe333403f82e7807e33a401f82af803e341400f825b00de34840178d3d001e35640338d75004e369c0038b930046235c00187330002116c000008f (by decide +kernel)

private theorem row196607 : Complete 196607 :=
  complete_of_check 196607 31
    0x3fff8915dffe24c67ff894dd7fe25a65ff898587fe26860ff89bdd6fe27665bf89f586fe28460bf8a2d84fe292413f8a7380fe2a0403f8613807e2a7401f85db803e2ae400f858704de2b540378af1005e2c340078b2904ce2d140338b61004e2df40038baf004623cc001874f000211dc0000073 (by decide +kernel)

private theorem row131071 : Complete 131071 :=
  complete_of_check 131071 22
    0xfffe1e377ff87a9d7fe1f174ff87e1c3fe1ff60ff881903fe0cec07f831f00fe0c0c01f82cb003e09dc077883500de2144017886d001e222403388a5004e230400388dd0046243c001876b0002124c0000057 (by decide +kernel)

private theorem row262143 : Complete 262143 :=
  complete_of_check 262143 29
    0x3fff84d1dffe13b67ff8509d7fe14965ff854187fe15741ff857983fe16540ff85b105fe173407f85e904fe181403f862f007e17dc00f85bf05de18f4077865904de19d40378691005e1ab400786c904ce1b940338701004e1c74003873900461d540018787000212bc000003b (by decide +kernel)

private theorem row524287 : Complete 524287 :=
  complete_of_check 524287 29
    0x3fff81c1dffe07767ff81f91ffe08543ff823107fe09340ff82690dfe0a1417f82a101fe0af413f82d900fe0bd401f8311003e0cb4377834905de0d94077838104de0e7403783b9005e0f5400783f104ce10340338429004e11140038461004611f400184990002132c000001f (by decide +kernel)

private theorem row1048575 : Complete 1048575 :=
  complete_of_check 1048575 32
    0xfffe006dfff801d3ffe00e47ff80552ffe01c43ff808d07fe02a40ff80c52dfe038437f80fd05fe046407f813504fe054403f816d007e062400f81a52dde06f437781a105de0614077816904de05340378131005e045400780f904ce037403380c1004e02940038089004601b40018051000200d40000019 (by decide +kernel)

public theorem class1023 : ∀ b ∈ extensions 10 10 1023, Complete b := by
  have known : extensions 10 10 1023 = [1023,2047,4095,20479,8191,24575,57343,188415,16383,32767,65535,196607,131071,262143,524287,1048575] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1023
  · exact row2047
  · exact row4095
  · exact row20479
  · exact row8191
  · exact row24575
  · exact row57343
  · exact row188415
  · exact row16383
  · exact row32767
  · exact row65535
  · exact row196607
  · exact row131071
  · exact row262143
  · exact row524287
  · exact row1048575

end LeapsInBounds.Proofs.AffineGeneralSeven
