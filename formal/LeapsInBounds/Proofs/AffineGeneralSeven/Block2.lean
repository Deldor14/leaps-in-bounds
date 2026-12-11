module

public import LeapsInBounds.Proofs.AffineGeneralSeven.Witness
import Mathlib.Tactic

/-! # Relabeling certificates for six-line prefixes

Each entry records the fifteen new signs, the index of a representative
and the signed permutation carrying it to the full word. Lean checks
all relabelings as well as equality with the admissible suffix spectrum. -/

namespace LeapsInBounds.Proofs.AffineGeneralSeven

private theorem row140 : Complete 140 :=
  complete_of_check 140 30
    0xfffebe43effafc8fffcbeb3eff2fe4fbf4c003edd3038fbf0c073edc3054fbe0c1c3cf830a8fb60c233cd830c4f260c1e74983041f22069874881a0dfbc0899bcf0237efb408a7bcd023b6f2408fbb49030e0f200902b48030fcf000909b4003118e000972b00031348000b0ec0000506 (by decide +kernel)

private theorem row524428 : Complete 524428 :=
  complete_of_check 524428 25
    0x3fffaf96fbff1f0bfff453bfbfd10a7efd4004fb74f3d3efc33ddfb70c337ef82768f3e09cc3ed823e8f3608ec3c982298f2206b47ef012def3c050bbed0134ef340520bc901348f2004d93c0011dce000470180059102001895c00053c6 (by decide +kernel)

private theorem row16524 : Complete 16524 :=
  complete_of_check 16524 32
    0xfffebecbeffc7f4fffd1f63eff4810fbf520b3edd4864fbf12123edc4880fbe12273cf848d4fb6122e3cd848f0f2612297498486dfbc088bbcf02346e3c094fbed02282f3408e6b8d0255af2408f4b4903cdee24095db0903e12e040964b0103e4a8040addc01010f2e00096bb0003e828000af9c000094a (by decide +kernel)

private theorem row540812 : Complete 540812 :=
  complete_of_check 540812 29
    0x3fffafcefbff1febfff443ffbfd4b77efd3fccfb74f2f3efc3fe8fb70f363ef8274cf3e09c53ed823ccf3608e53c98227cfbc04b0bcf01412e3c053cbed01332f340519b8d01444f2404cb38901310e040462181058d820418d78010585ee000469180058f4200188ec000546e (by decide +kernel)

private theorem row606348 : Complete 606348 :=
  complete_of_check 606348 28
    0xfffebfabeffc816fffd0037eff3fd5fbf50427edd3df0fbf10473edc3e0cfbe0a583cf82944fb6095c3cd82554fbc04a9bcf013f6e3c053598f05bd2fb404c5bcd0144ae34054398d05bee61416d70850630a604168a08106342004167298005a442001887c0005586 (by decide +kernel)

private theorem row868492 : Complete 868492 :=
  complete_of_check 868492 28
    0xfffec01beffc832fffccfcfeff3ff1fbf50497edd3e28fbf10507edc3e44fbe0a5f3ed8258cfbc04479ef0588a6bc167d98f05b46fb404639ed058de6b4168b98d05b6269416998a50601661416df885061826041698081061ba00417d798005a7c200188380005d82 (by decide +kernel)

private theorem row639116 : Complete 639116 :=
  complete_of_check 639116 19
    0x3fffb022fbff213bfff3cfdfbfcf317efd3df9fbf0f8c7ef82b58f3e0acf3ef0128af3c04f6b8f014ba63c16ed88f0629a21c18b4885062ee20418c980105b362001879c0005682 (by decide +kernel)

private theorem row901260 : Complete 901260 :=
  complete_of_check 901260 21
    0x3fffb03efbff21abfff30e3fbfcf387efd3e15fbf0f937ef82b74fbc04399ef058526bc166f8af05f5263c16ca88f0611229c17e98870614a29417f78850616620418678010611e200187580005eb6 (by decide +kernel)

private theorem row876684 : Complete 876684 :=
  complete_of_check 876684 38
    0xfffec169fffa25ffbff2219effa227fffc9dc5fff12d7fbfc9d55eff12bbfbf4a5a5efd129ffb74ad85edd1283fbf0a615efc1117fb70adf5edc10df7bd1620daf459ef7b51612dad459b769517d2ca545f9f7bc19105af0642563c19001ed063586b418cf18d06304694186d0a506461614185f0850647d60418040810646600417ec9800602c200186bc0005dba (by decide +kernel)

private theorem row909452 : Complete 909452 :=
  complete_of_check 909452 30
    0xfffec1d9fffa297fbff2289effa27bfffc8fc5fff1347fbfc8f55eff132bfbf495e5efd130ffbf09655efc11877bd1635daf45a272bd1697ca74600f29517f5def063616bc18d14af061bd63c18ca48f061a129c191688706492294191d885064ae2041927801061562001864c0005eee (by decide +kernel)

private theorem row878732 : Complete 878732 :=
  complete_of_check 878732 38
    0xfffec249fffa377fbff22f9effa33f6bfe94dffff27397ffc509feff271d7bfc502daff14ebfbf4a535efd13ef6bf4533fedd2b457b744f4dadd14b36bd56f2dad55baf69558a4ca5562cb6bd16cfdad45b236951842ca5461436bc190258f063ed6b418c818d062e869418660a5064996141858085064b560417f60810648200417fa98005ff4200185dc0005dd6 (by decide +kernel)

private theorem row911500 : Complete 911500 :=
  complete_of_check 911500 33
    0x3fffb0c77ffe8ebfeffc8f37bfe8e4daffa553fffc8ee5fff1485fbfc8e75eff14696bfc5137efd255d7bf4510dafd15116bd56fc4af55b6529d58c0ca5562e76bd16d6caf45b8129d185eca54615f6bc18c34af0618563c18bc48f0616929c191f887064b1294192d885064d6204192e801061722001856c0005f0a (by decide +kernel)

private theorem row915596 : Complete 915596 :=
  complete_of_check 915596 30
    0xfffec23dfffa3e7fbff22edeffa3cb6bfe95bcaffa58bfffc8a85fff1351fbfc8a15eff13356bfc4c64aff11912bdd6384a7763572bd568c4a75633b29558c7caf45a6929d186cca5461972bc180648f05fe129c1918887064792941926885064b92041927401061aa200184fc0005ed7 (by decide +kernel)

private theorem row1046668 : Complete 1046668 :=
  complete_of_check 1046668 30
    0xfffe69ddfffa4033ffe907cbffa5c32bfe969ffff1ae77ffc4db4fff11e52ffc4724aff11ad2fdd6464af758fd2ddd89b4a7762512bd56934a756235295587f4af45a8529d18864a5461e12bc180d48f05ffd29c18714870618d294186a4850617120418554010611d200184e40005ebb (by decide +kernel)

private theorem row916620 : Complete 916620 :=
  complete_of_check 916620 21
    0x3fffb0577ffec32beffc8837bfef35daffbe0b2bfef90ca7fab7e29de4370a77584829d566d0a555b2029d17d20a54610829c17e708705fd429418500850615c2041865001061e22001841c0005e9f (by decide +kernel)

private theorem row1047692 : Complete 1047692 :=
  complete_of_check 1047692 23
    0x3fff9a237ffec398fffb1022ffec478affbe7b2dfeb108a7fabee2dde13c0a7789342ddd4ec0a77545829d555c0a55566c29d175b0a545ea029c176908705dc029417b608505f0920417bb40105eb520017b440005e99 (by decide +kernel)

public theorem class140 : ∀ b ∈ extensions 10 10 140, Complete b := by
  have known : extensions 10 10 140 = [140,524428,16524,540812,606348,868492,639116,901260,876684,909452,878732,911500,915596,1046668,916620,1047692] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row140
  · exact row524428
  · exact row16524
  · exact row540812
  · exact row606348
  · exact row868492
  · exact row639116
  · exact row901260
  · exact row876684
  · exact row909452
  · exact row878732
  · exact row911500
  · exact row915596
  · exact row1046668
  · exact row916620
  · exact row1047692

private theorem row396 : Complete 396 :=
  complete_of_check 396 22
    0xfffec4ebeffc20cfffd07c3eff4228fbf50913efc33c1fbe0ce97cf83389d3e0ccd74b832c5d260c09748819f1fbc0892bcf02362d3c0f14b4b03ca6d240f3eb4803d16d000f4cb0003e9e8000b07c00007c2 (by decide +kernel)

private theorem row16780 : Complete 16780 :=
  complete_of_check 16780 26
    0xfffec55beffc8f6fffd4637eff5171fbf54947efc4ad5fbe12ae7cf84a9dd3e129274b849d9d2612147ef02212f3c08cab4f03c36e3c0948b0f03da2d2c0f22b0b03ddad240f30b0903df6c040f8ba0102b5b00404a5b0003e668000af2c0000bea (by decide +kernel)

private theorem row49548 : Complete 49548 :=
  complete_of_check 49548 25
    0x3fffb172fbff244bfff4cf5fbfd3367efd4df1fbf13837ef84f89f3e13db74f84f35d2e13b17ef021f6f3c08c3b4f03c1ae3c0941b0f03d8683c0abaf4b03c6ec2c0f6fa0b02b0780c0ac8c03015528040acfc01013e68000aebc0000de2 (by decide +kernel)

private theorem row115084 : Complete 115084 :=
  complete_of_check 115084 20
    0xfffec63beffc92efffcdbe7eff36ddfbf4e747efc39edfbe117d7cf845d9d3e11377ef021daf3c08bcb4f03bfee3c093ab0f03d6a83c0ab3c0f0160701c058c803015de004053180000fa2 (by decide +kernel)

private theorem row639372 : Complete 639372 :=
  complete_of_check 639372 19
    0x3fffb1aafbff252bfff38f1fbfce2e7efd3b3dfbf0edd7ef82cfcf3e0b383ef0126ef3c04efb8f0149e63c16e688f0627e03c1716c87062b601c172180305c3200416f080005746 (by decide +kernel)

private theorem row901516 : Complete 901516 :=
  complete_of_check 901516 20
    0xfffebc1feffc7bffffcbc8feff38d5fbf4ed67efc3b91fbe0b463ef010ca7bc160d9af059a22bc176418f05b0e23c17b100f05f3429c17e28870612e01c18ad003063be00418a980005e67 (by decide +kernel)

private theorem row909708 : Complete 909708 :=
  complete_of_check 909708 28
    0xfffebbadfffa2cffbff1e8deffa2b3fffc8235fff0eb9fbfc81c5eff0e9dfbf485b5efd1025fbf08625efc10417bd15f25af457ad2bd15ba4a745fc07bc173a1af05d202bc176b18f05e1c23c17b800f05e5929c17e90870614801c18b4003063da00418b780005e4b (by decide +kernel)

private theorem row911756 : Complete 911756 :=
  complete_of_check 911756 30
    0xfffebb3dfffa457fbff1e1deffa43b6bfe977ffff20557ffc3a07eff20397bfc3995aff0e49fbf48545efd10096bf43fb5af557752bd55ac4a75604c6bd15e44af456cd29d17fe1af05d3c2bc177218f05e3823c17c040f05e3d29c17f70870616401c18bb003063f600418be80005e2f (by decide +kernel)

private theorem row915852 : Complete 915852 :=
  complete_of_check 915852 27
    0x3fffae977ffe923feffc74f7bfe91cdaffa5fb2bfe985ffff1f757ffc3297eff1f597bfc3225aff0c6d2bfc27a4af754f129dd8210af555ed29d581a0af4562529d180c0af05de923c177340f05d4129c18050870618001c18c20030640400418cc80005e13 (by decide +kernel)

private theorem row1046924 : Complete 1046924 :=
  complete_of_check 1046924 27
    0x3fff97677ffe92acfffa4c72ffe993caffa633fffc60adfff0cc13ffc28f4bff0a212bfc2814bf755292bdd5434b77594c29dd6ae0af5560929d56a70af4564129d16a00af0562023c15b200f0578c29c169908705b8901c16db40305b5100416cd40005b19 (by decide +kernel)

private theorem row916876 : Complete 916876 :=
  complete_of_check 916876 17
    0x3fffae437ffec71beffc6fb7bfef51daffbeb32bfefb3ca7fab9a29de43e0a77586429d56740a745f6429c17ee08705ff001c181100306098004187a00005df7 (by decide +kernel)

private theorem row1047948 : Complete 1047948 :=
  complete_of_check 1047948 19
    0x3fff96f77ffec788fffb1fe2ffec868affbeeb2dfeb178a7fac0a2dde1430a7789502ddd4f30a77547429d55630a74570d29c15bc487056d501c15ae4030569d00415a040005665 (by decide +kernel)

public theorem class396 : ∀ b ∈ extensions 10 10 396, Complete b := by
  have known : extensions 10 10 396 = [396,16780,49548,115084,639372,901516,909708,911756,915852,1046924,916876,1047948] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row396
  · exact row16780
  · exact row49548
  · exact row115084
  · exact row639372
  · exact row901516
  · exact row909708
  · exact row911756
  · exact row915852
  · exact row1046924
  · exact row916876
  · exact row1047948

private theorem row172 : Complete 172 :=
  complete_of_check 172 32
    0xfffec933effb284f3fecbd3fff3268fbfcca83cff3310fbf4caf3cfd332cfb74cb63cdd3348f3e4cd93cd9339cf264cee349933d4f3e0ce03cd83095f260c1774983009f220691748819d5f3c09bfbcd02736f2409dbb49033f0f2009e2b480340cf0009e9b4003428e000a6eb00034448000a9ec000053e (by decide +kernel)

private theorem row524460 : Complete 524460 :=
  complete_of_check 524460 26
    0xfffec94beffc966f3ff39bbfff451ffbfd1037cff43f1fbf4fec3cfd3f5cfb74f283cdd3c4cf3e49b73cd9235cf2648913cf826f8f3608de3c982260f2206ad7cf0159af34050a3c9012d8f2004bd3c00116ce000454180058bc200183ac00053fe (by decide +kernel)

private theorem row16556 : Complete 16556 :=
  complete_of_check 16556 34
    0xfffec9bbeffc998f3ff2823fff497cfbfd26d3cff4a24fbf52743cfd4a40fb7527b3cdd4a5cf3e529e3cd94ab0f2652b334994ae8f3e12a53cd848c1f26122274984835f3c09b1b8f0292ef3409c6b8d0294af2409d4b4903feee240a59b0904122e040a60b010413e8040a5fc010112ae000a67b00041768000a82c0000982 (by decide +kernel)

private theorem row540844 : Complete 540844 :=
  complete_of_check 540844 30
    0xfffeca2beffc99ef3ff3a2bfff4423fbfd4b07cff529cfbf4fe53cfd3f40fb74f213cdd3c30f3e49a93cd92324f2648833cf826c0f3608d03c982228f3c055fb8f0155cf34050338d013f0f2404af389012a0e04044618105884204190f80105896e00044d180058a02001833c00054a6 (by decide +kernel)

private theorem row606380 : Complete 606380 :=
  complete_of_check 606380 28
    0xfffeca9beffc9baf3ff3a9bfff3fb9fbfcfe77cff3f81fbf503b7cfd40c8fb74f753cdd3d9cf3e4a433cd9251cf3e0a4a3cd82538f3c0558b8f015ee63c1710bcd014ece34053418d05bcc61416d008506406604167c08106422004168098005a0c200182cc00055be (by decide +kernel)

private theorem row639148 : Complete 639148 :=
  complete_of_check 639148 20
    0xfffecb0beffc9d6f3ff3b0bfff3ca9fbfcf237cff3c71fbf4f777cfd3dc1f3e4ac13cf82b20f3c0551b8f015d263c170988f063b221c18f3885063ea2041900c0105b522001825c000569e (by decide +kernel)

private theorem row18604 : Complete 18604 :=
  complete_of_check 18604 42
    0xfffecb7beffc9f2f3ff3bd38ffc3e2fffd3a13eff4ea0f3fd3c438ff43bffbf53af3cfd4f2ce3f512efedd4ed8f3753d238dd44d7f3e53d938f945b7f3653e038d945d3f2653e734994e07e26517bf09939e7e3c4b32b8d12ce6e244b40b0913b6fe044b47b0113b8b8044860c011103be3c0ac9b8d02b42e240ad7b0903e2be040adeb0103e478040963c010119ae000ae5b0003ed38000986c00009f2 (by decide +kernel)

private theorem row542892 : Complete 542892 :=
  complete_of_check 542892 38
    0xfffecbebeffca0ef3ff3beb8ffc3c6fffd101feff52a5f3fd4a278ff526dfbf4fde3cfd3f24e3f4fc23edd3c68f374f0538dd3bf8f3e49a238f9266cf3648c238d922ecf26487c389921d4e3c454938d113b8e24449a381110c4604560c08115cee00455f0f8f01540e3404f538901284e0404381810584c20418d6c01058eae00043f18005868200181ec00054fa (by decide +kernel)

private theorem row608428 : Complete 608428 :=
  complete_of_check 608428 39
    0x3fffb316fbff28abcffcf16e3ff130bfff3f65fbfcfd27cff3f2de3fcfc47efd40d1f3f502d78fd4099fb74f6e3cdd3d80e374f593cf928f0e3e4a353cd92500e36493938f115b063c570138d1149863456e518515b0821457889811599c2045749801157a7e3c057318f05c20e34052d18d05bb061416c908506323604166e0810633f004168e980059d42001817c00055f6 (by decide +kernel)

private theorem row641196 : Complete 641196 :=
  complete_of_check 641196 29
    0x3fffb332fbff291bcffcf32e3ff137bfff3c55fbfcf0e7cff3c1de3fcf007efd3da5f3f4f6278fd3d6df3e4aba38f92acce3c458118f15c5823c57ccc8715e5a214578f88115d4200455e2f8f0162663c171e88f062b321c18b3c85062eb20418c1c0105b6e2001810c00056ba (by decide +kernel)

private theorem row616620 : Complete 616620 :=
  complete_of_check 616620 39
    0x3fffb34efbff298bcffcf4ee3ff16f98ffacc3fffc9b97eff26adf3fc9a478ff267563fc54b7efd2915f3f4a3e78fd28dd63f456e7edd2b0df374abc78dd2ad5637458358f55c0d635571858555f3a2155794d8f16399634589e18515eca21457b998115d96204576c801156e363c18eb18d0629461418430850619b60417d3081061b7004169c98005f682001809c000562e (by decide +kernel)

private theorem row878764 : Complete 878764 :=
  complete_of_check 878764 45
    0x3fffb3837ffe9bdfeffca977bfe9afdaffa92763feac7ffff27017ffc5677eff26c97bfc5605aff156563fc5527efd29317bf4556dafd15f163f45757edd2b297b7454fdadd15cb637458a5af55c4563d570a5ad55c1f635571f5a5563ab29558f4985562ba21558b598f163b563458ac18516132214585398115f8e20457ea80115fc663c18f458d062cc61418510850649660417e80810645e004180898005fbc2001802c0005df2 (by decide +kernel)

private theorem row649388 : Complete 649388 :=
  complete_of_check 649388 32
    0xfffece1beffca9af3ff3dab8ffc5da63feb37ffff2365fbfc8cb7cff2311e3fc8bd58ff13c1fbf49497cfd2509e3f493b58fd14a163d56e748f55b1121d5786c8555e3763c58a048f15ec321c57b7c8515f022045773801156c763c18ae48f0613121c1851c8506163204185fc0105b8a20017fbc00056d6 (by decide +kernel)

private theorem row911532 : Complete 911532 :=
  complete_of_check 911532 38
    0xfffec2adfffa72ffbff235deffa7136bfea50d8ffab3bfffc8e05fff1431fbfc8d25eff14156bfc4fe58ff13ddfbf49505efd14f56bf453658fd14bd6bd56f54af55b4963d56ee48f55b2d29d58ffc875632a29558fb885562f263c58a748f1611521c58688851616a20457f880115ffe63c18b548f0614d21c1925485064b2204191e8010618e20017f4c0005dbf (by decide +kernel)

private theorem row653484 : Complete 653484 :=
  complete_of_check 653484 29
    0x3fffb3a2fbff2adbcffcf86e3ff17d98ffacfb23feb45ffff224dfbfc8857cff21f9e3fc87758ff127123fc43348f7583921dd739c8f559a521d5747c8555d3b23c5763c8715dab2145771c8115dea0045587c8f05f8d21c17e8c8505fdb2041804c0105a6320017edc00056f2 (by decide +kernel)

private theorem row915628 : Complete 915628 :=
  complete_of_check 915628 38
    0xfffec1cdfffa767fbff227deffa74b6bfea57caffa97b63fead5c8ffab73fffc89a5fff12e1fbfc88c5eff12c56bfc4aa4aff112163fc4a348ff10e92bdd62348f7585529dd910887763622bd567e48f559c129d59098875634629559028855630e23c57d5487161be21458618811601a004580d88f05fa921c1917485064812041919401061c620017e6c0005da3 (by decide +kernel)

private theorem row1046700 : Complete 1046700 :=
  complete_of_check 1046700 36
    0xfffe696dfffa7833ffe9e7cbffa9b32bfea65c8ffab8ffffc6b2dfff12fd3ffc45d4bff11592bfc44f48ff11052fdd6314af758a923dd61c4b77610129dd839487760912bd568548f559dd29d583248756075295582b4855605923c57dc4871603d214580148115fcd00457de48f05fc521c180848505fe920417ec40105f5d20017e540005d87 (by decide +kernel)

private theorem row654508 : Complete 654508 :=
  complete_of_check 654508 21
    0x3fffb3befbff2b4bcffce0ee3fee7b98ffbb7623feee4887fa18a21de410887757ca21d55eb8855579221c55ba885156ce20455898011564221c17efc8505ff7204180bc0105a7f20017d8c000570e (by decide +kernel)

private theorem row916652 : Complete 916652 :=
  complete_of_check 916652 28
    0xfffec07dfffb3dafbff212deffbfe76bff046caffc14263fef8c88ffbe4e29fea61887fa59629de4450877918429dd620087758d429d567b08755a2429556cf08555b5821c569708515b82204569a80115a8621c180308506178204186c0010621a20017d1c0005d6b (by decide +kernel)

private theorem row1047724 : Complete 1047724 :=
  complete_of_check 1047724 29
    0x3fff99eb7ffecfd8fffb4122ffed0b8affc16f23fefb68b7faa8229fea84887fa6222dde14a0a77896c21de2770b7753e829dd524087754e429d556a087555e029555a2085556a421c5586085156c020455b7001156f821c177c48505dd5204176e40105d81200176740005d65 (by decide +kernel)

public theorem class172 : ∀ b ∈ extensions 10 10 172, Complete b := by
  have known : extensions 10 10 172 = [172,524460,16556,540844,606380,639148,18604,542892,608428,641196,616620,878764,649388,911532,653484,915628,1046700,654508,916652,1047724] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row172
  · exact row524460
  · exact row16556
  · exact row540844
  · exact row606380
  · exact row639148
  · exact row18604
  · exact row542892
  · exact row608428
  · exact row641196
  · exact row616620
  · exact row878764
  · exact row649388
  · exact row911532
  · exact row653484
  · exact row915628
  · exact row1046700
  · exact row654508
  · exact row916652
  · exact row1047724

private theorem row428 : Complete 428 :=
  complete_of_check 428 26
    0xfffed12beffc27cf3ff0b43fff4260fbfd0a63cff42ecfbf50ad3cfd4308f3e50c934f942f5d2e50a874994231f3e0cd474f83319d2e0caa74982fedd22066e7cf026e2d3c0fd8b4b03fb6d241002b4804026d001010b00041928000a97c00007de (by decide +kernel)

private theorem row16812 : Complete 16812 :=
  complete_of_check 16812 30
    0xfffed19beffcaeef3ff3e8bfff5155fbfd44e7cff511dfbf548d7cfd5219f3e54c034f95213d2e548bf499524bf3e129974f84a2dd2e126f74984819f3c09aab4f03f46e3c0a44b0f040ced2c0fe6b0b040ead240ff4b0904106c041047e010296300404acb000415a8000a7bc0000c06 (by decide +kernel)

private theorem row49580 : Complete 49580 :=
  complete_of_check 49580 28
    0xfffed20beffcb0af3ff3efbfff4cbdfbfd3287cff4c85fbf53757cfd4db9f3e54cc74f951dbd2e547dfcf84f51d3e13c674b84ea9f3c09a3b4f03f2ae3c0a3db0f040b283c0a3cf4b03f7ec2c1032e0b0290f80c0a4ac030156e8040a51c01014028000a74c0000dfe (by decide +kernel)

private theorem row115116 : Complete 115116 :=
  complete_of_check 115116 22
    0xfffed27beffcb26f3ff3f6bfff36c1fbfcda97cff3689fbf4e6d7cfd3999f3e516874f944a5f3e116f74f844c1f3c099cb4f03f0ee3c0a36b0f0409683c0a35c0f015b301c0573c03015fa004053880000fbe (by decide +kernel)

private theorem row639404 : Complete 639404 :=
  complete_of_check 639404 20
    0xfffed2ebeffcb42f3ff3fdbfff389dfbfce207cff3865fbf4ec87cfd3b05f3e4b2a3cf82cc4f3c054ab8f015b663c170288f0639603c1701c87063af01c1708c0305c4e00416f780005762 (by decide +kernel)

private theorem row18860 : Complete 18860 :=
  complete_of_check 18860 36
    0xfffed35beffcb5ef3ff404b8ffc3a3fffd4407eff50e5f3fd43278ff4387fbf547f7cfd51e1e3f5127fcf9532bd3e536cf8f9459bc3e4e64f4b94dcfc2e4e6bf4994debc264e72f8f12caec3c4ebff0b13b1bc244ecdf0113b538044859c011101fe3c0ac2b0f03dbbc2c0f75f0903df3c040f83e010257300404c8b0003eb7800097fc0000c76 (by decide +kernel)

private theorem row51628 : Complete 51628 :=
  complete_of_check 51628 37
    0x3fffb4f2fbff2debcffd02ee3ff0daffff4c69fbfd3137cff4c31e3fd0d3fefd4d9df3f536078fd4483f3e54c574f94d7be3e515ff0f9395bd2e5365f0b93977e3c4b24b0f13ac783c483df0b13ae382c4844e031212f00c43f2e011214b0044400f8f02aeec3c0f60e0f02503c2c0f67e0b0251f80c094ec03014ef8040955c01014568000978c0000e52 (by decide +kernel)

private theorem row117164 : Complete 117164 :=
  complete_of_check 117164 30
    0xfffed43beffcb96f3ff412b8ffc333fffcd9b7eff3651f3fcd8d78ff3619fbf4e5f7cfd3961e3f4e517cf94585d3e512278f94569c3e4e4ff8f12c76c3c4eaae0f120db03c43ddc0710f9300c43ebc0110fe7e3c0ab4b0f03d6783c0939c0f0149b01c052dc03014d3004054680000ff6 (by decide +kernel)

private theorem row641452 : Complete 641452 :=
  complete_of_check 641452 30
    0xfffed4abeffcbb2f3ff419b8ffc4fafffce127eff382df3fce0478ff37f5fbf4eba7cfd3acde3f4eac7cf92c8ce3e4b1c38f1164263c572588f15f1703c55c6c8715e7601c55cdc031575300455dbf8f0160a63c171788f0627b03c16e5c870629701c16ecc0305bcf00416fe8000577e (by decide +kernel)

private theorem row649644 : Complete 649644 :=
  complete_of_check 649644 32
    0xfffed51beffcbcef3ff420b8ffc61263feb4cffff2001fbfc7f27cff1fade3fc7e458ff0dbdfbf48467cfd20fde3f483858fd0f7d63d55c848f5565d21d577fd8f15f1d23c57a440f1565721c57a9c071567300c55a3c01156ab63c17ce48f05ec903c16c2c870610f01c16c9c0305b4300416d7c000579a (by decide +kernel)

private theorem row911788 : Complete 911788 :=
  complete_of_check 911788 37
    0x3fffaeb37ffe9f5feffc76b7bfe9eedaffa9cf63feaeaffff201d7ffc38b7eff1fe57bfc3845aff0df563fc3767efd21357bf43f45afd0fb563f43e65af557592bd55a558f5573d23d559e4a7560a021d587c18f15e7023c57ab40f15e0521c5876807161f600c58298011605263c179508f05ee503c17884870619c01c18c90030641200418c580005d33 (by decide +kernel)

private theorem row653740 : Complete 653740 :=
  complete_of_check 653740 29
    0x3fffb562fbff2fabcffd09ee3ff18b98ffad4f23feb5affff1f21fbfc7ba7cff1ecde3fc7ac58ff0bc523fc24948f7544921dd732c8f5556121d5740c8f15d5d03c5556c8715d7301c555dc03155af0045579c8f05d9503c1667c8705f4f01c166ec03059f3004168ac00057b6 (by decide +kernel)

private theorem row915884 : Complete 915884 :=
  complete_of_check 915884 37
    0x3fffae7b7ffea03feffc7337bfe9fcdaffa9eb2bfea81d8ffabc723feaf8ffff1f3d7ffc30d7eff1f057bfc3065aff0bfd2bfc25e58ff0be123fc2504af7549d23dd5194a7760d821dd8910af555b523d555f4a7560bc21d588a08f15d7903c57424871621201c588b803160c2004581b88f05db103c1749487061b801c18d00030642e00418d380005d17 (by decide +kernel)

private theorem row1046956 : Complete 1046956 :=
  complete_of_check 1046956 35
    0x3fff974b7ffea0acfffa8472ffea8fcaffaa2323feaffffff180f7ffc3144fff09cd2ffc26c4aff099523fc2574bf754d52bdd52e48f754812ddd65a0a775afd21dd6b14af555d123d55664a755ae121d56aa48f1570003c55f808715a8d01c569540315a1d004567948f056e403c15ea08705a7101c168e40305a010041672400059ad (by decide +kernel)

private theorem row654764 : Complete 654764 :=
  complete_of_check 654764 19
    0x3fffb57efbff301bcffce2ae3fee8298ffbbae23feef2887fa1a621de4178877580221d55f98871570601c5564c03155cb0045580c8705f6b01c1675c0305a0f0041691c00057ee (by decide +kernel)

private theorem row916908 : Complete 916908 :=
  complete_of_check 916908 25
    0x3fffae277ffed66beffc6df7bff015daffc15e2bff05e98ffbe6a23fefa18a7fa9a221fe96c8a77913021de4680a77589c21dd63c0a755a0821d569008715a7801c56a500315ada00456a88870602801c1818003060b4004188800005cfb (by decide +kernel)

private theorem row1047980 : Complete 1047980 :=
  complete_of_check 1047980 26
    0xfffe5b6dfffb5b63ffed748bffb5ee2bff06c88ffbef62dfeaa78a7faa2e21fe98f8b77854429de262087789f82ddd5010a7754ac21dd5400a7555c421d557f0871564901c5584403155d900455684870562d01c157d403055bd004156140005569 (by decide +kernel)

public theorem class428 : ∀ b ∈ extensions 10 10 428, Complete b := by
  have known : extensions 10 10 428 = [428,16812,49580,115116,639404,18860,51628,117164,641452,649644,911788,653740,915884,1046956,654764,916908,1047980] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row428
  · exact row16812
  · exact row49580
  · exact row115116
  · exact row639404
  · exact row18860
  · exact row51628
  · exact row117164
  · exact row641452
  · exact row649644
  · exact row911788
  · exact row653740
  · exact row915884
  · exact row1046956
  · exact row654764
  · exact row916908
  · exact row1047980

private theorem row492 : Complete 492 :=
  complete_of_check 492 25
    0x3fffb60afbff0d73cffc394d3ff0f33fff4340fbfd0de3cff43b0d3fd0fa34fb439dd2ed0d974f942d9d2e50a174994215d3e0cbf74b8328dd260bf47488199dd3c110134b04420d24110f34804458d00111d300040778000a19c00007fa (by decide +kernel)

private theorem row16876 : Complete 16876 :=
  complete_of_check 16876 28
    0xfffed89beffcc22f3ff42eb4ffcf03fffd4167eff503df3fd40874ff4eedd3ed406f4bb5037d3e5445f4b95133d26545af4f84a11d2e1268749847fdd3c14a8b0f03f7bd2c14afb0b03f97d2414b6b0903fcfc040ffae010274f00404b3b000405b80009fdc0000c22 (by decide +kernel)

private theorem row49644 : Complete 49644 :=
  complete_of_check 49644 26
    0xfffed90beffcc3ef3ff435b4ffce93fffd2e97eff4b89f3fd2db74ff4a01d3ed3eaf4bb4fc7d3e5430f4b950dfd3e13bf74b84e8dd3c14a1b0f03f2783c09a2f4b0529fc2c0fd0e0b026a780c09b0c030158a80409c5c010141e80009efc0000e1a (by decide +kernel)

private theorem row115180 : Complete 115180 :=
  complete_of_check 115180 19
    0x3fffb65efbff316bcffd0f2d3ff39dffff351dfbfcd407cff34e5d3fccbb74fb42c9d3e50e374f843c5d3c149ab0f03f0b83c099bc0f0152701c0550c030155f004053f80000fda (by decide +kernel)

private theorem row18924 : Complete 18924 :=
  complete_of_check 18924 37
    0x3fffb67afbff31dbcffd10ed3ff285f8ffc2dfc3fecc0ffff4fe9fbfd3f37cff4fb1d3fd27ef8ff42c3c3fccb9f4fb4b67c3ecd37f4bb4b83c2ecd3ef4f94c7fc3e4da0f4b94c9bc2e4da7f4994cd3c264db5f0f1385fc2c4e1ef09138b3c044e33e011206b00443a5f0f03c6bc2c0f21f0903cbfc040f36e01023cf00404cfb0003d4b800091dc0000c92 (by decide +kernel)

private theorem row51692 : Complete 51692 :=
  complete_of_check 51692 38
    0xfffeda5beffcc92f3ff44ab4ffc9a7e3ff0a2f0ffb293fffd2cd7eff4b19f3fd2bf74ff4991e3fd09bf0ff3277d3ed2bdf0fb346fd2ed2c4f0bb348bd3e530af0f9362fd2e5311f0b9364bc3c4e02e0f11fa7c2c4e09e0b11fc380c47f7c0310e0b804480cc0110e5fc3c0f05e0f0230bc2c0f0ce0b0232780c08d0c030140f80408e5c0101472800090fc0000e6e (by decide +kernel)

private theorem row117228 : Complete 117228 :=
  complete_of_check 117228 29
    0x3fffb6b2fbff32bbcffd146d3ff25bf8ffc253c3fec96ffff34adfbfcd247cff3475d3fcc9f78ff3459c3fcc9174fb4275c3ecd14f4f94355c3e4d84f0f137ef83c47e2c0f10db701c4374c0310def0044390f0f03bfb83c08bbc0f013bb01c04f5c03013f30040511c0001012 (by decide +kernel)

private theorem row55788 : Complete 55788 :=
  complete_of_check 55788 38
    0xfffedb3beffcccaf3ff458b4ffc803e3ff086f0ffafd783fe668ffff493dfbfd2487cff4905d3fd1fb78ff41ffc3fcbeee0ff1987d3ed23ff0fb315f83ec709f4bb491bc2ecc5ee0bb1c4383cc787e0b31e3b80cc795c03307eb83c47b1e0b11ee380c47bfc0310c1380447d4c0110c8383c087ce0b0220f80c088ac03012bf804089fc010132f80008adc0000ea6 (by decide +kernel)

private theorem row121324 : Complete 121324 :=
  complete_of_check 121324 32
    0xfffedbabeffcce6f3ff45fb4ffc7cbe3ff078f0ffaf9f83fe65affff319dfbfcc607cff3165d3fcbf078ff3149c3fcbe260ff194fd3ed08170fb314383ec702e0f31e0303cc1e5c07307b300cc1f3e0f11eab03c42efc0710bdb00c42fdc0110c6783c0875c0f0126b01c04a1c03012a300404c4c000102e (by decide +kernel)

private theorem row129516 : Complete 129516 :=
  complete_of_check 129516 30
    0xfffedc1beffcd02f3ff466b4ffc67be3ff071f0ffadc383fe59dc0ff8027fffc7197eff1c49f3fc70b74ff198de3fc70470ff195583fc59840ff001103dc072c07701e703cc136c07304f700cc14bc0f1091f01c424ec03109730044278c0f010c701c0438c030111b0040462c000104a (by decide +kernel)

private theorem row653804 : Complete 653804 :=
  complete_of_check 653804 30
    0xfffedc8beffcd1ef3ff46db8ffc64a63feb61c8ffada303fe64dffff1e79fbfc7907cff1e25e3fc78258ff079d23fc13840ff01d123dd4e840f7534d21dd72bc077536303cd4e6c07353b700cd4fbc0f1544301c5517c0315497004553ac0f0583301c1613c03058870041636c00057d2 (by decide +kernel)

private theorem row915948 : Complete 915948 :=
  complete_of_check 915948 36
    0xfffeb97dfffa87ffbff1c5deffa8636bfea96caffaa7763feb06c8ffac3703fe6fcffff1e957ffc2037eff1e5d7bfc1fc5aff07d52bfc14d58ff07b923fc13f40ff01ed2bdd4fd48f753bd03dd4da4a7760f421dd8980077637e03cd72d4073626600cd83e80f15cd101c5892803160de004582280f05ced01c18d70030644a00418da80005cdf (by decide +kernel)

private theorem row1047020 : Complete 1047020 :=
  complete_of_check 1047020 34
    0xfffe5cbdfffa89b3ffea2dcbffaaaf2bfeaa4c8ffac5303fe77affff17f37ffc20a4fff05a52ffc15b4aff055123fc14640ff02092fdd50b4af7541123dd4f640f753852ddd6644a77597521dd6564077593d03cd6060073592100cd63340f157fc01c5641403158b1004561e40f057c401c163a40305895004161740005841 (by decide +kernel)

private theorem row130540 : Complete 130540 :=
  complete_of_check 130540 20
    0xfffedcfbeffcd3af3ff398b4ffc697e3fee90b0ffaddf83fe5a4c0ff804301fe017c077821f01dc080c073051300cc152c071095700c4263c01109ff01c043fc03011370040469c0001066 (by decide +kernel)

private theorem row654828 : Complete 654828 :=
  complete_of_check 654828 22
    0xfffedd6beffcd56f3ff391b8ffba2663feef988ffaf6b03fe646c87fa1c201fe63fc877907a01de4258877581e01dd4dfc07353d300cd502c071547b00c552cc011550701c161ac03058a3004163dc000580a (by decide +kernel)

private theorem row916972 : Complete 916972 :=
  complete_of_check 916972 27
    0x3fffae0b7ffedddbeffc6c37bff01cdaffc1962bfed0ed8ffbea223fec4ac0ff9bd729fea6f887fa5ce01fe6eeca77914c21de46f007791f429dd62e0877590c01dd64a0073594400cd65800715ab000c56bd80115abe01c181f003060d0004188f00005cc3 (by decide +kernel)

private theorem row1048044 : Complete 1048044 :=
  complete_of_check 1048044 28
    0xfffe5afdfffb7923ffedeb8bffb7d72bfed7ec8ffb22703fe773cb7faaba29fea92887fa65a01fe76ccb77856029de26908778a1401de2930b77542029dd5320877551c01dd5534073553100cd5374071551500c55304011548901c153e403054a5004151b40005451 (by decide +kernel)

public theorem class492 : ∀ b ∈ extensions 10 10 492, Complete b := by
  have known : extensions 10 10 492 = [492,16876,49644,115180,18924,51692,117228,55788,121324,129516,653804,915948,1047020,130540,654828,916972,1048044] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row492
  · exact row16876
  · exact row49644
  · exact row115180
  · exact row18924
  · exact row51692
  · exact row117228
  · exact row55788
  · exact row121324
  · exact row129516
  · exact row653804
  · exact row915948
  · exact row1047020
  · exact row130540
  · exact row654828
  · exact row916972
  · exact row1048044

private theorem row1004 : Complete 1004 :=
  complete_of_check 1004 27
    0x3fffb7e6dffeefcb5ffbf02d3ff49cffff44eddffd13475ff44b5d3fd0ee75fb4499d3ed0e075bb447dd2ed0d274f942bdd2e509a749941f9d3e0cb874b83271d260bed74881981d3c13a0f4b0497bd2411f5f4804687d0011a8f00046bf80011c4c0001e66 (by decide +kernel)

private theorem row17388 : Complete 17388 :=
  complete_of_check 17388 30
    0xfffee00b7ffbc0ed7fefc7b4ffd28ffffd41d77ff4f41d7fd3c974ff4f09d7ed479f4fb50cfd6ed361f4bb4c37d3e53edf4b94b03d265242f4f849f5d2e1265f49847f3d3c13a7f0f04ebbd2c126cf0b049cfd241203f090482bc041211e010489b004088eb00046db80011cbc0001f0e (by decide +kernel)

private theorem row50156 : Complete 50156 :=
  complete_of_check 50156 28
    0xfffee07b7ffbc2ad7fefceb4ffd296fffd2f077ff4a55d7fd28e74ff4a1dd7ed487f4fb5123d6ed36ff4bb4c8bd3e5409f4b94b73d3e13bcf4b84a07d3c13c3f0f04f2b83c13d8f4b04a23c2c128fe0b04a7780c12a4c03026d28041234c010235280011d9c0001fee (by decide +kernel)

private theorem row115692 : Complete 115692 :=
  complete_of_check 115692 20
    0xfffee0eb7ffbc46d7fefd5b4ffc3f8fffcd4e77ff3341d7fccc974ff3309d7ed0c074fb42e5d3e50ea74f843e1d3c10f030f044bc83c116e00f02cd601c0acc8030293a00409528000213e (by decide +kernel)

private theorem row19436 : Complete 19436 :=
  complete_of_check 19436 37
    0x3fffb856dffef18b5ffbf72d3ff4aaf0ffc3fefffd40177ff4ed1d7fd3ad74ff4e99c3fd39f75fb5203d3ed43af0fb5107d6ed368f4bb4c53c2ed31bf4f94fd3c3e53fbf4b94b1fc2e52cef4994927c265250f0f1500bc2c52d5f091495fc0451eaa011478e00448b1b0f04ed7c2c127af0904863c04121fe01048b700408a3b00046f780011d2c0001f62 (by decide +kernel)

private theorem row52204 : Complete 52204 :=
  complete_of_check 52204 38
    0xfffee1cb7ffbc7ed7fefe3b4ffd2c7c3ff106bfff4b51dffd27975ff49c9d3fd26b70ff4975d7ed48ef4fb513fc3ed456f5bb4ddbd2ed329f0bb4cc3d3e5410f0f9505fd2e52e3f0b94babc3c541ee0f15097c2c52f1e0b14be380c51d5803127ce80451dc8011244ec3c13d1e0f04f7fc2c1296e0b04aaf80c123080302726804123bc01023a680011e0c0002042 (by decide +kernel)

private theorem row117740 : Complete 117740 :=
  complete_of_check 117740 28
    0xfffee23b7ffbc9ad7fefeab4ffc414c3ff145bfff34c9dffccb475ff32b5d3fcca670ff3261d7ed0ab74fb4291c3ed09674f94371c3e50ce70f144f483c518300f12d4601c4aef803129e2004497cb0f044d883c117500f02cf201c0ad38030295600409598000215a (by decide +kernel)

private theorem row56300 : Complete 56300 :=
  complete_of_check 56300 38
    0xfffee2ab7ffbcb6d7feff1b4ffd2e3c3ff10da0ffc452fffd25677ff485dd7fd20974ff4809c3fd1f460ff4681d7ed495f4fb5177c3ed464e0fb51afd6ed37df4bb4cdfc2ed33ee0bb4d1783cd472e0b34d3380cd1c08033287683c542ce0b14bff80c51c78031280680451ce8011248683c13e6e0b04acb80c12228030275e8041229801023de80011e7c000207a (by decide +kernel)

private theorem row187372 : Complete 187372 :=
  complete_of_check 187372 44
    0xfffee31b7ffbcd29ffef50b5ffbfe297ff014a1ffc06e83ff11bbfff47b0dffd21e67ff46f1d7fd21065ff46d587fd1ae60ff469dd7ed2b725fb4c1087ed35820fb4e5cd6ed384e5bb4e2f86ed392e0bb4d4f87cd35120f34e4086cd399e0b34d6b84cd1a48133446580cd1ab8033408683c538920b14c1b80c51b28031406a80451b980113d5a83c138220b04ae780c120d80303ffa804121b80103cea80011eec00038de (by decide +kernel)

private theorem row121836 : Complete 121836 :=
  complete_of_check 121836 31
    0x3fffb8e2dffef3bb5ffbffed3ff10c30ffc53283ff153bfff31b9dffcc0c75ff2ff9d3fcbf770ff2fa583fcb7275fb423dd3ed08870fb41e983ed07360f3464403ccb6680732c2e00cca9ba0f1462803c4b5880712bda00c4a7f8011260e83c117c00f02d0e01c0ada80302972004096080002176 (by decide +kernel)

private theorem row252908 : Complete 252908 :=
  complete_of_check 252908 37
    0x3fffaf14dffec3527ffb1d0d7fecf925ffb5a487fede020ffba58fffcbbe37ff304d9ffcb8e75ff301597fcb8761ff2e0183fcb7975fb33c897ecd6221fb376483ece8f21f3374807cce4920f33a2003ccef801733d3001ccfa70133404000cd06420f13a0403c4eea00713e6400c505600113ec683c0e7a00f03b7001c0f8b0030412e0040f8780003b62 (by decide +kernel)

private theorem row130028 : Complete 130028 :=
  complete_of_check 130028 28
    0xfffee3fb7ffbd0ad7ff006b4ffc44cc3ff15220ffc66603fe130ffff1c81dffc67f75ff19c5d3fc66a70ff197183fc59f40ff002d03dc64c40771bed03ccb6d80732c4a00ccaa280f12d7e01c4afd80312a1a004498a80f02d2a01c0ae18030298e004096780002192 (by decide +kernel)

private theorem row261100 : Complete 261100 :=
  complete_of_check 261100 37
    0x3fffaf30dffec3c27ffb1ecd7fed0025ffb5c087fede701ff846983fee9d00ff84a1fffc72777ff1a199ffc5bb75ff19e197fc5b461ff16b507fc02060ff169903fc01241f718dd03dc64541771b9901dc6f441f32f4903ccbd94173310901ccc494133341900ccd0d40f13bc401c4fa0003141740044fb880f03b8c01c0f920030414a0040f9580003b9a (by decide +kernel)

private theorem row523244 : Complete 523244 :=
  complete_of_check 523244 35
    0x3fff988cdffe6d227ff9d401ffe10543ff843107fe11340ff8485fffc5f237ff1a359ffc5c247ff00d50ffc02e41ff009d03fc01943f718a507dc63040f718f90ddc6d841771b7d01dc6ed41f320c003cc86f0173242401cc972013327a400cca6e00f121a001c496b0031299c0044ae500f0218401c0964003029800040ade00002d1c (by decide +kernel)

private theorem row1047532 : Complete 1047532 :=
  complete_of_check 1047532 39
    0x3fff80fb7ffe0ff0fff86d41ffe2250bff8b340ffe35901ff8f5c03fe42b3fff01b07ffc0ce0fff05c11ffc09e4bff05890ffc09741ff024103fc0894bf70ac40fdc34401f70f2403dc4240b77125d0ddc4904177122501dc48241f30f0803cc41d017311ed01cc4744133117d00cc45840f1105801c446d40311145004444340f0103c01c046640301129004043c400010d5 (by decide +kernel)

private theorem row131052 : Complete 131052 :=
  complete_of_check 131052 19
    0x3fffb91adffef49b5ffc036d3ff11a30ffba5e83fee9e80ff84a701fe122c07790b201dc77940732c6600ccaa980712c1200c4a8d8011264601c0ae8803029aa004096e800021ae (by decide +kernel)

private theorem row262124 : Complete 262124 :=
  complete_of_check 262124 26
    0xfffebd337ffb10c9ffec8235ffb41c97fed7721ffb7b807fe1d060ffba9603fe1dfc17f88e501fe1d8c17786e801de2d201771d9101dc7724173320501ccc88413335d900ccd7d40713ef000c506e80113efe01c0fb5003041820040fa380003bd2 (by decide +kernel)

private theorem row524268 : Complete 524268 :=
  complete_of_check 524268 27
    0x3fff98e0dffe6e727ff9d941ffe1bb43ff870907fe1c940ff875d0dfe22b417f88c901fe241c377864005de19e00778ad80ddc75641771d7501dc76b417324cc01cc9950133284c00cca910071263800c4a8a00112c0401c098700302a0c0040afa00002d70 (by decide +kernel)

private theorem row1048556 : Complete 1048556 :=
  complete_of_check 1048556 31
    0x3fff808b7ffe11b0fff87441ffe23a0bff8bb10ffe2e541ff8b7903fe2d74b7f8b410dfe2c9417f8b0901fe2bb4b77857c0dde1740177860801de29f4b770ad10ddc2ad41770a9901dc29841730a4501cc28a413309d500cc26e40710a0d00c42674011096501c027c4030098100402524000092d (by decide +kernel)

public theorem class1004 : ∀ b ∈ extensions 10 10 1004, Complete b := by
  have known : extensions 10 10 1004 = [1004,17388,50156,115692,19436,52204,117740,56300,187372,121836,252908,130028,261100,523244,1047532,131052,262124,524268,1048556] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1004
  · exact row17388
  · exact row50156
  · exact row115692
  · exact row19436
  · exact row52204
  · exact row117740
  · exact row56300
  · exact row187372
  · exact row121836
  · exact row252908
  · exact row130028
  · exact row261100
  · exact row523244
  · exact row1047532
  · exact row131052
  · exact row262124
  · exact row524268
  · exact row1048556

private theorem row508 : Complete 508 :=
  complete_of_check 508 19
    0x3fffb936fbff1243cffc4acd3ff13234bfc4e4d2ef14034bb432dd2e5093749941ddd2e0c9574982f99d22065974b0451cd24114e34804554d000e94b000377a8000a20c0000816 (by decide +kernel)

private theorem row16892 : Complete 16892 :=
  complete_of_check 16892 21
    0x3fffb952fbff35cbcffd1d2d3ff3c7f4bfcf3bd2ef41bf4bb5053d2e5453f4995187d2e125a749847c5d2c1103b0b03fb3d24110ab0904007c040cf7a010276b00404bab000359e8000a04c0000c3e (by decide +kernel)

private theorem row49660 : Complete 49660 :=
  complete_of_check 49660 18
    0xfffee5bbeffcd8ef3ff47bb4ffceafd2ff3b2f4bbcfffd2ed3f8f4b950fbd2e139c74b043f2c2c0fd7e0b026df80c09bec03015a680409ccc010143a80009f6c0000e36 (by decide +kernel)

private theorem row18940 : Complete 18940 :=
  complete_of_check 18940 29
    0x3fffb98afbff36abcffd20ad3ff28cf8ffc2fbc3fecc7f4bfca4fc2feccef4bbcbbbc2eed4cf4bb4b9fc2ecd45f4b94cb7c2e4daef4994cefc264dbcf0b13897c244e3af0112f0e8044821c0110eb3c2c0f28f0903cf7c040c33a01023eb00404d6b00031ca8000924c0000cae (by decide +kernel)

private theorem row51708 : Complete 51708 :=
  complete_of_check 51708 28
    0xfffee69beffcdc6f3ff489b4ffc9c3e3ff0a9f0ffb2afd2ff277f0bfb2cbd2ef2d2f0bbb4c3d2ed2cbf0bb34a7d2e5318f0b93667c2c4e10e0b11ffb80c4805c0310e278044813c0110e7bc2c0f13e0b0235f80c08dec030142b80408ecc010148e8000916c0000e8a (by decide +kernel)

private theorem row55804 : Complete 55804 :=
  complete_of_check 55804 31
    0x3fffb9c2fbff378bcffd242d3ff207f8ffc237c3febfce0ff99bfd2ff215f0bfb02b82fe67df4bbc953c2eec6ce0bb9c7bd2ed24df0bb319782ec717e0b31e7380cc7a3c033080782c47c6e0311f3700c430be0111f6f0044327e0b0224780c0898c03012db80408a6c010134b80008b4c0000ec2 (by decide +kernel)

private theorem row56828 : Complete 56828 :=
  complete_of_check 56828 29
    0x3fffb9defbff37fbcffcae2d3ff20ef8ffb3cec3fec03e0ff99dbd2ff21cf0bfb04782fe684e03f9a2fd2ef1edb0bbaefe82ee725e03b97ce80ce06d8033833e80cc5f78033082380c45fe80310c4b804460580110cbb80c06ad803012f780406b480101367800073280000ede (by decide +kernel)

private theorem row65020 : Complete 65020 :=
  complete_of_check 65020 20
    0xfffee7ebeffce1af3ff305b4ffc6cfe3fed63b0ffae1783fe5b2f4bfc6ebc2feb8ce0bf96e780fe5c0c03f80cf00de09cc03385bb00cc167c03109c7004428dc030116f0040477c0000f16 (by decide +kernel)

private theorem row130556 : Complete 130556 :=
  complete_of_check 130556 19
    0x3fffba16fbff38dbcffcd66d3ff1acf8ffb76ac3feb7ee0ff96af03fe01ec07f809700fe02cc077823b00de095c033858300cc159c03109ab0044286c03011530040470c0001082 (by decide +kernel)

private theorem row654844 : Complete 654844 :=
  complete_of_check 654844 20
    0xfffee8cbeffce52f3ff352b8ffb74e63fee4a88ffaf4f03fe638c87fa0c601fe631c03f98ab21de3c380778f2a00de34580338aca00cd509c03154cf0045548c03058bf0041644c0005826 (by decide +kernel)

private theorem row916988 : Complete 916988 :=
  complete_of_check 916988 24
    0xfffeb7bdfffba4efbff1a9deffc46b6bff0118affb41f63fef4d88ffb10f03fe6e7ca7fa7aa21fe90a807f9b8300fe6d9ca77916821de4760077921000de48b0033925600cd6628031596e0045654803060ec004189600005ca7 (by decide +kernel)

private theorem row1048060 : Complete 1048060 :=
  complete_of_check 1048060 24
    0xfffe5a8dfffba6a3ffeea4cbffb7bb2bfed77c8ffb20b03fe765cb7fa8c229fea14887fa4d201fe75ec03f9d5f2dde1660a7789c021de28c00778a8400de2a800338abc00cd50d4031541900454f8403053fd00414f1400053a9 (by decide +kernel)

public theorem class508 : ∀ b ∈ extensions 10 10 508, Complete b := by
  have known : extensions 10 10 508 = [508,16892,49660,18940,51708,55804,56828,65020,130556,654844,916988,1048060] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row508
  · exact row16892
  · exact row49660
  · exact row18940
  · exact row51708
  · exact row55804
  · exact row56828
  · exact row65020
  · exact row130556
  · exact row654844
  · exact row916988
  · exact row1048060

private theorem row1020 : Complete 1020 :=
  complete_of_check 1020 22
    0xfffeea8b7ffbd5ed7ff027f4ffbf17d6fef5cf4bfbc07d6eeeadf4bbb7fbd6ece52f4bb361fd2e4d17f499314fd2e0c92f4982f8fd22065274b03267d240beaf4802dcfd000b7af0002e078000b96c0001e9e (by decide +kernel)

private theorem row17404 : Complete 17404 :=
  complete_of_check 17404 24
    0xfffeeafb7ffbd7ad7ff02ef4ffbf33d6fef63f4bfbc23d6eeeb4f4bbb817d6ece59f4bb363bd2e4d1ef499316bd2e0ca0f4982fc7d2c0ca7f0b032bbd240bf8f0902fffc040c06e010306f004089cb0002e238000b9dc0001f46 (by decide +kernel)

private theorem row50172 : Complete 50172 :=
  complete_of_check 50172 21
    0x3fffbadadffef65b5ffc0c2d3fefe1f5bfbdc7d2fef1df5bbbb0bd2eee1af5bb399fd2ecda3f4b934ebd2e0cbcf4b0330fc2c0ccae0b0336380c0cdfc030270a8040c29c010238a8000babc0002026 (by decide +kernel)

private theorem row19452 : Complete 19452 :=
  complete_of_check 19452 31
    0x3fffbaf6dffef6cb5ffc0d7d3fefd3f0ffbf6bd6fef6af4bfbc3fc2fef16f5bbbaefd2eee0cf0bbb84fd6ece60f4bb3657c2ecd9cf4b93497c2e4d2cf4993187c264c68f0b134cfc244c6ff0112ef28044bb5801122e2c2c0cb5f0903037c040c14e010308b00408aab0002e3f8000ba4c0001f7e (by decide +kernel)

private theorem row52220 : Complete 52220 :=
  complete_of_check 52220 30
    0xfffeec4b7ffbdced7ff03cf4ffbfa3c3fefeff5bfbde3d2fef24f0bfbcafd6eeec9f4bbb887c2eee28f5bb39bbd2ecdaaf0bb36c7d2e4d41f0b93523c2c4d4fe0b1355b80c4ba7803127ea8044bae8011246ac2c0cd1e0b0339b80c0c25803027428040c30c01023c28000bb2c000205e (by decide +kernel)

private theorem row56316 : Complete 56316 :=
  complete_of_check 56316 33
    0x3fffbb2edffef7ab5ffc10fd3feff6f0ffc01383ff00bf5bfbdffd2fef32f0bfbd0382fef47f5bbbb43d2eee2ff0bbb8f782eee44f5bb39d7d2ecdb8f0bb36ff82ecdc6e0b3373780ccb928033289282c4d5de0312e6600c4a08a0112e820044928a0b033b780c0c178030277a8040c1e801023fa8000bb9c0002096 (by decide +kernel)

private theorem row187388 : Complete 187388 :=
  complete_of_check 187388 37
    0x3fffbb4adffef81a7ffbeaed7ff045a5ffc16387ff066e0ffc04bd6fef8de5bfbe6f86fefa9e0bfbd3bd6eeedee5bbbbb386eeefae0bbb92fd6ece7ce5bb3a0f86ece8ae0bb375386cce91e0b3376f84ccb7681333a6380ccb7d8033378b82c4d64e0312e1200c4d6be0112e2e0044c76e0b033d380c0c02803033ef8040c10801030df8000bc0c0002f1f (by decide +kernel)

private theorem row57340 : Complete 57340 :=
  complete_of_check 57340 30
    0xfffeed9b7ffbe22d7ff04af4ffbff7c3fecfaa0ffb406d6fef86f4bfbce7c2fec36a0bfb0f680fe6d3b5bbbb5fd2eee36f0bbaf1a82eebcda03b989280ce0398033840280cc5c6803328ae80c45cd8031283e80445d4801124be80c069180302796804069880102416800072b800020b2 (by decide +kernel)

private theorem row188412 : Complete 188412 :=
  complete_of_check 188412 37
    0x3fffbb82dffef8fa7ffbecad7ff051e5ffc17f87fed0fa0ffb422d6fef94e5bfbe8b86fec4ba0bfb11284fe6f6a03f9ba2d6eeee5e5bbbbcf86eebdba0bbaf5284ee647a03b98e684ce00f813384aa80ce01d8033847284cc5a381333a7f80cc5aa803337a780c45b1803135cb80445b8801131f780c06758030340b8040683801030fb800072480002f3b (by decide +kernel)

private theorem row65532 : Complete 65532 :=
  complete_of_check 65532 20
    0xfffeee7b7ffbe5ad7ff053b4ffc067c3fed6aa0ffb5c6d6fefb0f4bfbd57c2fec75a0bfb1f280fe751803f841b00de226803386da00cca328031285a0044936803027b2004090c800020ce (by decide +kernel)

private theorem row196604 : Complete 196604 :=
  complete_of_check 196604 26
    0xfffeeeeb7ffbe769ffefb9b5ffc16a97ff06de1ffb5fe83fed78b5bfbedf96fefbee1bfb22a82fec83a13f9dd204fe2d4e03f9d9a00fe1bcc137875800de23b8133878200ce1d281333a9b00ccdf0c03135e70044c84c03034270040c45c0002f57 (by decide +kernel)

private theorem row131068 : Complete 131068 :=
  complete_of_check 131068 18
    0xfffeef5b7ffbe92d7ff061b4ffc083c3fede1a0ffb7a203fe11bc07f845300fe10dc0778f6200de35a80338b3a00ccab080312a520044998803029c60040975800021ca (by decide +kernel)

private theorem row262140 : Complete 262140 :=
  complete_of_check 262140 26
    0xfffebda37ffb1289ffec8935ffb43897fed7e21ffb7da07fe2e9e0ffb7be03fe1d1c17f8b8b01fe1cac13f8b6f00fe1c3c177870401de2d90137872000de2e00133873c00ce2ea813337b500ccdf7c03136030044c8bc03034430040c4cc0002f73 (by decide +kernel)

private theorem row524284 : Complete 524284 :=
  complete_of_check 524284 26
    0xfffe64637ff9bd49ffe77307ff8b4d0ffe2da41ff8b8503fe23ac37f8d7d05fe367c07f88cf04fe360c03f88b30dde1970177869401de2bd013786b000de2c4013386cc00ce2cb013328bc00ccaad00312a980044b1600302a7c0040b0f00002da8 (by decide +kernel)

private theorem row1048572 : Complete 1048572 :=
  complete_of_check 1048572 29
    0x3fff80537ffe1290fff87891ffe1db4bff87510ffe1cd41ff871903fe1bf4b7f86e10dfe1b1417f86a901fe1a3413f867100fe1954b7785b40dde17b0177863901de1874137860100de179413385c900ce164413305ad00cc15d4031055900441484030053d0040141400004e9 (by decide +kernel)

public theorem class1020 : ∀ b ∈ extensions 10 10 1020, Complete b := by
  have known : extensions 10 10 1020 = [1020,17404,50172,19452,52220,56316,187388,57340,188412,65532,196604,131068,262140,524284,1048572] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1020
  · exact row17404
  · exact row50172
  · exact row19452
  · exact row52220
  · exact row56316
  · exact row187388
  · exact row57340
  · exact row188412
  · exact row65532
  · exact row196604
  · exact row131068
  · exact row262140
  · exact row524284
  · exact row1048572

end LeapsInBounds.Proofs.AffineGeneralSeven
