module

public import LeapsInBounds.Proofs.AffineGeneralSeven.Witness
import Mathlib.Tactic

/-! # Relabeling certificates for six-line prefixes

Each entry records the fifteen new signs, the index of a representative
and the signed permutation carrying it to the full word. Lean checks
all relabelings as well as equality with the admissible suffix spectrum. -/

namespace LeapsInBounds.Proofs.AffineGeneralSeven

private theorem row513 : Complete 513 :=
  complete_of_check 513 25
    0x3fffd354ffbf4dc3feed38cffb84227fec0f1dff303427fe80ee5ff2033b7f880cd1de2032d75880c45d2202077fe01ceeff00742bf801d26de0092df5802837d200a29ff001d42dc00c7bb50035c2d000de7b0003a76800119880001686 (by decide +kernel)

private theorem row131585 : Complete 131585 :=
  complete_of_check 131585 25
    0x3fffd35affbf8e1ffeed937ffb8480ffec121fff3048effe8138bff204e9ff88137dde204d8758812f1ff806bdbfc01b12fe006cbb780240fd6009e3ff001b4adc00c3ca7003d1bd400d00a500402b84011138100468a800115280002dd2 (by decide +kernel)

private theorem row393729 : Complete 393729 :=
  complete_of_check 393729 21
    0x3fffd376ffbf64bbfeed547ffb8296ffec0a93ff302abffe80cdfff2033eff880ef3de203b5ffe0183aff00615bf801872de0082aff00188edc00bcca700390f1c00dc5c3004d13040146ac00041d6 (by decide +kernel)

private theorem row918017 : Complete 918017 :=
  complete_of_check 918017 20
    0xfffe427ffef91faffba294bfee0a77ffb0183bfcc05d6ffa00b8bfc802aafe200a3bfe0015aff00048bf800106fc0003a9f00171e3c00b93870037332c011c183004d2f0401471c000463b (by decide +kernel)

private theorem row983553 : Complete 983553 :=
  complete_of_check 983553 22
    0xfffe3ccffef9216ffba2a2bfee0617ffb018cffcc05f2ffa00bfbfc802c6ff8005d9fe0178eff0004f9fc017727d005d58f402e862d011cf9f00173a3c00b9a870035732c011c883004bfb040142bc000461f (by decide +kernel)

private theorem row1016321 : Complete 1016321 :=
  complete_of_check 1016321 19
    0x3fff8d1fffbe48cbfee8aa6ffb8177ffec05fbffa00c6bfe001927f805ea8fe01cbb3d80bb68b6047923d00baf8b4047763c00ba8870035572c011d683004bdf0401424c0004603 (by decide +kernel)

private theorem row991745 : Complete 991745 :=
  complete_of_check 991745 29
    0x3fff8efb7ffe739ffef93827fbe6bbffee8cd67fba60cffee02eb7fb8058ffec03077fb005fffcc03237f30066dfe417977f105ecdf441cb23d10bb8cb44479b7f806a9dfc01a827d006998f40307e2d0122a9f001a4a3c00c18870033b32c0122383004ac704013e5c00045e7 (by decide +kernel)

private theorem row1024513 : Complete 1024513 :=
  complete_of_check 1024513 28
    0xfffe340dfff9d03ffbe4ebdfef9b0bffba33c9fee984fffb80acdfee012bffb00b3dfec01477f905decfe4175f3d90ba3cb6447473d10bb1cb44477f7f806a2cfe01a6f3d80c21cb6048b33d00c2fcb4048eb3c00c26870033972c0123183004aab04013dec00045cb (by decide +kernel)

private theorem row1028609 : Complete 1028609 :=
  complete_of_check 1028609 31
    0x3fff8ce77ffe747cfff9d3bffbe4e4dfef9b273fbe6d0ffee8eea7fba61acfee9887ffb80a5dfee010f3fb803ccfe617273d98b95cb66470f3f905d0cf642e732d911cacf442eab2d111d8cfe01a533d80c1acb6048973d00c28cb4048cf3c00cdec700335f2c012a3c3004a7304013d7c00045af (by decide +kernel)

private theorem row1029633 : Complete 1029633 :=
  complete_of_check 1029633 29
    0x3fff8ccb7ffe92b8fffb1e7ffbe4dddfefa4063fbec3acf6fbd12ffba3b39feea0a23fbabcacf6eb9063d9adc38b66cd0a3d98dca8b664d263d90d5a8b644bf23d10d538b444bd63d80cea8b604abe3d00ce38b404aa23c00cd58700431f2c0129a830052fb04014c8c0004593 (by decide +kernel)

private theorem row1031681 : Complete 1031681 :=
  complete_of_check 1031681 19
    0x3fff8c5b7ffea0b8fffb5bbffbe4c1dfefa7863fbecfecf6fc0222dbf111cb67c6742d9b4688b6651be2d914298b44508a2d813e38b404f722c013d58300533904014c740004577 (by decide +kernel)

private theorem row1048065 : Complete 1048065 :=
  complete_of_check 1048065 18
    0xfffe20cdfffa89e3ffede5cbffba6f2dff19b4b6fc5432dde59c0b67adbc2d9b0700b6646512d9118d4b4446192d8117f4b4045e12c01171430045a9040116340004571 (by decide +kernel)

public theorem class513 : ∀ b ∈ extensions 10 10 513, Complete b := by
  have known : extensions 10 10 513 = [513,131585,393729,918017,983553,1016321,991745,1024513,1028609,1029633,1031681,1048065] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row513
  · exact row131585
  · exact row393729
  · exact row918017
  · exact row983553
  · exact row1016321
  · exact row991745
  · exact row1024513
  · exact row1028609
  · exact row1029633
  · exact row1031681
  · exact row1048065

private theorem row769 : Complete 769 :=
  complete_of_check 769 25
    0x3fffd392ffbf72f3feed811ffb841b7fec0f01ffa03b277e80eaddea039d75a80e21de2032675880c29d2202007fe01cd2df808b6f7a02463d6809f8f780249bd600a06f480288bdc00c74b50035a6d000de0b0003a5a800114fc000197a (by decide +kernel)

private theorem row131841 : Complete 131841 :=
  complete_of_check 131841 25
    0x3fffd3aeffbf89bffeed91bffb8472ffec11e7ffa04dbf7e81353dea0521f5a81425de204d1758812d5ff806b6b7e022a3de808eef5a0273bde008fcf5802773dc00c35a7003cffd400cf9a500400f840110c810047da800114b80002fae (by decide +kernel)

private theorem row393985 : Complete 393985 :=
  complete_of_check 393985 19
    0x3fffd3caffbf652bfeed52bffb8288ffec0a3fffa0330f7e80ca7dea03a0f7880ebbff80607b7e01f77de80815f780208fdc00bc5a70038f31c00dbec3004cf70401463c00041f2 (by decide +kernel)

private theorem row164609 : Complete 164609 :=
  complete_of_check 164609 26
    0xffff4f9bfefe103ffbb631ffee115bffb045dffe812ffdfa04b8f7a81433d6a0567ffe01abedf8089ae7e0224fde808e0e7a02367d6809c0e5a026e79c80f15e5203f6784810fe81204e869c00f2ae5003fbb84011058100497e80011448000326a (by decide +kernel)

private theorem row426753 : Complete 426753 :=
  complete_of_check 426753 22
    0xffff500bfefd966ffbb535ffee09b3ffb0273ffe80c53dfa030df7a80e2fff80600b7e01f3f9f807c8f7a0201f9e80800e720384b1c80d9bc3204c6b0481440e700389f1c00db0c3004cbf0401455c0004262 (by decide +kernel)

private theorem row492289 : Complete 492289 :=
  complete_of_check 492289 20
    0xffff507bfefd993ffbb50bffee056fffb0169ffe8082bdfa0203ffe017e6df807a5e7e01e7b1f80719c760319f0d8124fc72034af0c812cdc1204feb1c00d47c3004ba70401416c0004342 (by decide +kernel)

private theorem row1016577 : Complete 1016577 :=
  complete_of_check 1016577 21
    0x3fff8ad3ffbe497ffee8ac2ffb8162ffec05c3ffa00cdbfe001ae7f805f18fe01c9f1f80720cf602ef61d80c6ecb6047ae0d81256c72034cb0c812d4c12050071c00d4ec3004bc3040141dc00044eb (by decide +kernel)

private theorem row1024769 : Complete 1024769 :=
  complete_of_check 1024769 28
    0xfffe2addfff9d57ffbe490dfef9b5fffba3439fee98a3ffb8097dfee00bbffb009edfec00d77f905c2cfe416ef3d90b8ecb6446f37f8068dcfe01a1b1f8067fcf60304f1d80c0ccb60487b0d81217c72032d30c81279c1204ed31c00cd0c3004a5704013d0c00044cf (by decide +kernel)

private theorem row1028865 : Complete 1028865 :=
  complete_of_check 1028865 31
    0x3fff8a9b7ffe75ccfff9d8fffbe489dfef9b7b3fbe6e5ffee8f227fba62fcfee98dbffb8090dfee009f3fb8020cfe616b73d98b80cb6646bb3f905b4cf642e1f2d911b5cfe019e31f80671cf6030171d80bfecb6048430d81209c72032b70c81272c1204eb71c00cc9c3004a3b04013c9c00044b3 (by decide +kernel)

private theorem row1029889 : Complete 1029889 :=
  complete_of_check 1029889 28
    0xfffe291dfffa4ca3ffec80ffef91ef7fbe9088fefb1073dbef4bbfee8f067fba82f8feeaf473dbae488f66b7462d9b3508f6637622d993578f6435862d913038f6033c61d8108fcb604ada0d81496472042af0c8148f412052051c010c0c3005221040147a40004497 (by decide +kernel)

private theorem row1031937 : Complete 1031937 :=
  complete_of_check 1031937 19
    0x3fff89d77ffea128fffb5d7ffbe45fdfefa7a23fbed05cf6fc03e2dbf118cb67c6902d9b39a4b664e4d2d9138c4b604e150d8137e43204ddd048136943004dc104013624000447b (by decide +kernel)

private theorem row1048321 : Complete 1048321 :=
  complete_of_check 1048321 18
    0xfffe16bdfffa8ba3ffedeccbffba9d2dfeea04b6fba652dde5a30b67add82d9ae924b663a2d2d90e844b6039f50d80e76432039bd0480e61430039a10400e5a4000394d (by decide +kernel)

public theorem class769 : ∀ b ∈ extensions 10 10 769, Complete b := by
  have known : extensions 10 10 769 = [769,131841,393985,164609,426753,492289,1016577,1024769,1028865,1029889,1031937,1048321] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row769
  · exact row131841
  · exact row393985
  · exact row164609
  · exact row426753
  · exact row492289
  · exact row1016577
  · exact row1024769
  · exact row1028865
  · exact row1029889
  · exact row1031937
  · exact row1048321

private theorem row833 : Complete 833 :=
  complete_of_check 833 29
    0x3fffd43adfff60abfefdcd8dfbf73d3feed7f5dfbb5ef7fee1051dfb840d77ea1019dea83ff75aa0fc5dfa03a477a80e59d6a038177880c7dd620303748807e5df808aff7a02447d6809f1f780247fd6009fff480286fdc00f54f5004063d00101ff000445f8001110c00019b2 (by decide +kernel)

private theorem row131905 : Complete 131905 :=
  complete_of_check 131905 29
    0x3fffd456dfff611bfefe253dfbf8d57feed8ffdfbb638ffee11afdfb8464f7ea131bdea8513f5aa14e9dfa04cdf7a8146bd6a050277881329d6204ae77e02287de808e7f5a0271fde008f5f5802757dc00f38e7003cc7d400ffce5003fd784014b7c10048128001109c0002fe6 (by decide +kernel)

private theorem row394049 : Complete 394049 :=
  complete_of_check 394049 22
    0xffff51cb7ffd862ffbf6adb7efe082ffbb543f7eed4f3ffb8281f7ee09ebdfa831bf7aa0e4bdfa0322f7a80e67de203a7f7e01f5bde8080ef7802073dc00e35e70038bb1c00db7c3004cdb040145cc000422a (by decide +kernel)

private theorem row164673 : Complete 164673 :=
  complete_of_check 164673 30
    0xffff523b7ffd87effbf839f7efe444ffbb62af7eed88fffb844ff7ee1123dfa84aaf7aa13fbd6a8559f7e812c7dea0505f5a81583df8088ce7e02217de808d2e7a0232fd6809b2e5a026af9c80f0ee5203f4b84814a9c1204ea29c00f23e5003f9f84014b0c10049b68001102c00032a2 (by decide +kernel)

private theorem row426817 : Complete 426817 :=
  complete_of_check 426817 25
    0x3fffd4aadfff626bfefdaffdfbf835bfeed4bbdfbb527ffee0997dfb825ef7ea0bffdea837df7e80c1bdea0384f7e01f079f807baf7a01fe79e807f2e720382f1c80d94c3204c4f0481439e70038831c00da9c3004ca3040144ec000429a (by decide +kernel)

private theorem row492353 : Complete 492353 :=
  complete_of_check 492353 22
    0xffff531b7ffd8b6ffbf65df7efe0f2ffbb504f7eed3f7ffb8154f7ee0537dfa81f5f7e807f3df80797e7e01e431f80712c76031830d81248c72034930c812c6c1204fcf1c00d40c3004b8b040140fc000437a (by decide +kernel)

private theorem row168769 : Complete 168769 :=
  complete_of_check 168769 38
    0xffff538b7ffd8d29fff5f33fefe093dfbf8d927efdce5ffbb61cf7eed8579fbb60effee1107dfb843ae7ee10cfdfa84a3e7ea1273dea84f7e7aa13c3d6a8552e5aa152f9f88877e7a222f7968899de7223c039488fc4e122526f04890ef67e021fb9e808c4e5a026939c80f07e5203f2f84814a2c1204f129c00f1ce5003f8384014a681004a2680010fbc0003312 (by decide +kernel)

private theorem row430913 : Complete 430913 :=
  complete_of_check 430913 33
    0x3fffd4fedfff63ba7ffd804ffbf6b1f7efe2429fbf7327feed483dfbb519e7eed44bffb8257f7ee09439fb8249f7ea0be39fa82f1f7aa0ddb9ea836fe7e21eb39e887e4e72237f71c88d86c322434d04890e167e01ecf9e807ebe72038131c80d8dc3204c330481432e70038671c00da2c3004c870401447c00042ee (by decide +kernel)

private theorem row496449 : Complete 496449 :=
  complete_of_check 496449 32
    0xffff546b7ffd90a9fff6083fefd95bdfbf897a7efdcadffbb4f6f7eed3bf9fbb4e8ffee051bdfb813fe7ee04e3dfa81eee7ea079f9f88782c7e21c131d88c52c36241fd1c88d16c322426d04890b067e01e271f8070bc76031670d81241c72034770c812bfc1204fb31c00d39c3004b6f0401408c00043b2 (by decide +kernel)

private theorem row504641 : Complete 504641 :=
  complete_of_check 504641 35
    0x3fffd54fdfff649a7ffd37d1ffe0807fefd93fdfbf8e027efd3611fbe0797feed387dfbb4dae7eed34f1fba0727fee020bdfb807be7ee01d31fb8004c7e616631d98653436619851f88655c7622f8b0d88bee472232470c88c9d412232e51f80663c7602fc30d811fbc720327f0c81264c12049f91c00cbbc3004a0304013bbc00043ea (by decide +kernel)

private theorem row1028929 : Complete 1028929 :=
  complete_of_check 1028929 38
    0xfffe298dfff9dab3ffe771c7ff9de3ffbe482dfef9bb33fbe6f3c7ef9bebffba4239fee98f73fba644c7ee992fffb8089dfee00673fb8012c7ee002f3f985a6c7e6167f3d98b79c7662dcb2d991a7c36646831f8865cc7622fa70d891f4c72232630c8925dc1224e7f1f8066ac7602fdf0d81202c720329b0c8126bc1204e9b1c00cc2c3004a1f04013c2c00043b7 (by decide +kernel)

private theorem row505665 : Complete 505665 :=
  complete_of_check 505665 32
    0xffff54cf7ffd9429fff4f447ff8511ffbf648f7efe2689fbf4ed47ef84f51dbe1ec7feed816dfbb72de7eed3991fba136476e87951d9a78043669e1d1d9870243661c251d88c504362315d1c88d144322346d0488d37476042070d8123f472042770c812bd41204b651c010b2c3004fa904014064000439b (by decide +kernel)

private theorem row1029953 : Complete 1029953 :=
  complete_of_check 1029953 38
    0xfffe28adfffa6523ffec87c7ffac5bffbe474dfefa5c63fbec48c7efac3f3dbefa6876fac23ffba41c9feea1ba3fbabd8c7eeadab3dbaef7876ead8f3d9ae878766c6422d9b38f8366d1cd3d98e8e876641cf2d99396836651b11d8907ac36251951c89096c322515d0489442476042230d8145e472042930c81450412050ed1c010b9c300512504014344000437f (by decide +kernel)

private theorem row507713 : Complete 507713 :=
  complete_of_check 507713 22
    0xffff537f7ffd95e9fff50247ff8549ffbf633f7efe0fc9fbf4fb47ef852d1dbe1f3436f87e90d9e79543669e390d98710436231790c88d22412234f90d8124643204b1104812e043004fc5040140d40004363 (by decide +kernel)

private theorem row1032001 : Complete 1032001 :=
  complete_of_check 1032001 27
    0x3fff89bb7ffea908fffb5f31ffeaa6ffef91637fbea6d8fefb4331fbea9fcf6fc18e1dbea98cb6fc07b0dbea1acb67c6ac0d9f1c00b66cd6d0d9b34d4b664d510d9934643624cfd0c8933141224c710d8133843204ca9048131543004c8d040130e40004347 (by decide +kernel)

private theorem row524097 : Complete 524097 :=
  complete_of_check 524097 20
    0xffff50df7ffd98c9fff50947ff85650ffe167437f88210dbe201437797dc0d9e7a343669e710d98717436231950c88d29412235150d8124d43204b2d04812e743004fe104014144000432b (by decide +kernel)

private theorem row1048385 : Complete 1048385 :=
  complete_of_check 1048385 27
    0x3fff85777ffeaac8fffb7e11ffeaadcbffb7c50ffea2fcb7fb7a90dfea28cb6fb78d0dbea21cb7796a80dde5c60b67adf40d9eb920b66b7710d9adce4b6637550d98dc7436237010c88db2412236750d80db9432036ad0480d96430036910400d8f40003621 (by decide +kernel)

public theorem class833 : ∀ b ∈ extensions 10 10 833, Complete b := by
  have known : extensions 10 10 833 = [833,131905,394049,164673,426817,492353,168769,430913,496449,504641,1028929,505665,1029953,507713,1032001,524097,1048385] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row833
  · exact row131905
  · exact row394049
  · exact row164673
  · exact row426817
  · exact row492353
  · exact row168769
  · exact row430913
  · exact row496449
  · exact row504641
  · exact row1028929
  · exact row505665
  · exact row1029953
  · exact row507713
  · exact row1032001
  · exact row524097
  · exact row1048385

private theorem row849 : Complete 849 :=
  complete_of_check 849 28
    0xffff554b7ffd996ffbf74437efdd2cdebf7523feed7d9dfbb5e877aed785deab5da75aad74ddea83f875aa0fa9dea038f75a80de9de2031875880bf1d2201f277a025ebd680a76f7802607d600a7df4802a67dc00faff5004152d001062b000403a8001007800019ce (by decide +kernel)

private theorem row131921 : Complete 131921 :=
  complete_of_check 131921 28
    0xffff55bb7ffd9b2ffbf88df7efe339debf8c07feeda4fdfbb68cf7aedb67deab6fcf5aadbc9dea8544f5aa14cddea051075a813edde204c37588129dde80957f5a0294fde0095ef580296bdc00f85e7003dfbd401049e500410b8400ff28100482e800100080003002 (by decide +kernel)

private theorem row394065 : Complete 394065 :=
  complete_of_check 394065 20
    0xffff562b7ffd9ceffbf6a6b7efe066debf812bfeed60bdfbb57bf7aed6b3deab5ddf7aa0fefdea0402f7881027de80854f780216fdc00ed6e7003b3f1c00e74c3004df30401494c0004246 (by decide +kernel)

private theorem row164689 : Complete 164689 :=
  complete_of_check 164689 28
    0xffff569b7ffd9eaffbf832f7efe428debf8ff7feeda17dfbb67ef7aedb4bdeab6f5f5aadc47dea8536f5aa15f3dea053df5a81559de80950e7a02527d680a4ce5a029179c80f69e52040d38480fdd81204ebe9c00f77e50040ef8400fe4810049d28000feb800032be (by decide +kernel)

private theorem row426833 : Complete 426833 :=
  complete_of_check 426833 22
    0xffff570b7ffda06ffbf6b8f7efe0badebf827bfeed5d3dfbb56df7aed697deab5d6f7aa0fb7dea03f4f7a021379e80846e7203aeb1c80e5fc3204d9f048147fe7003b231c00e6dc3004dd7040148dc00042b6 (by decide +kernel)

private theorem row168785 : Complete 168785 :=
  complete_of_check 168785 39
    0x3fffd5dedfff688a7ffd7b0ffbf81df7efe3489fbf74777afe32c9ebf7867feed9dfdfbb670e7eed9a7debb6cbe7aedb13deab6eee7aadb9fd6ab70ae5aadc0fdea852fe7aa14a3d6a8575e5aa15bb9e8893be5a228df9c88f5be522409b8488fc1812244b99e80942e5a028fb9c80f62e52040b78480fc881204f2e9c00f70e50040c68400fcf81004a428000fd68000332e (by decide +kernel)

private theorem row430929 : Complete 430929 :=
  complete_of_check 430929 32
    0xffff57eb7ffda3e9fff5fa3fefdaabdfbf889a7efdd01debf87ba7afddfdffbb566f7eed57f9fbb558f7aed67b9ebb597f7aad73f9eab5c8f7aa0f9b9ea83dfe7a220e39c88eacc72239470c891204122449d9e8083fe7203acf1c80e58c3204d830481478e7003b071c00e66c3004dbb0401486c000430a (by decide +kernel)

private theorem row169809 : Complete 169809 :=
  complete_of_check 169809 39
    0x3fffd616dfff696a7ffd6ecffbf80ff7efe1c09fbf76a77afe1a49ebf7b7672fde5cffbb7dcf7eedf579fbb76377aee1179ebb7b0672edf31deab8a7e7aae283d6ab8ede5aae39b9cab715a52adc029c8a580a52295ae848a5488122accc9c88ab2a52228d2848899a812245b59c80ab9a52028ee84809a181204f669c00ac0a500290a84009a881004a7a80009b680003366 (by decide +kernel)

private theorem row431953 : Complete 431953 :=
  complete_of_check 431953 35
    0x3fffd64bdfff69da7ffd708ffbf6a3f7efe2149fbf75c77afe1dc9ebf7a9672fde78ffbb5bfb7eedd7b9fbb757f7aedeaf9ebb7a4e72edf15deab79ba7aadf1f9cab726272296441c8ab1e0322ac94048ab2c27222c6e1c8915ac322457d048916667202c8a1c81161c320531704814ca67002ca61c01168c300533304014c080004326 (by decide +kernel)

private theorem row440145 : Complete 440145 :=
  complete_of_check 440145 32
    0xffff584f7ffda929fff5647fefda57dfbf88c27efd575debf87e27afd6719cbf5cd472f8f91ffbb5f7b7eedd0b9fbb55677aede079ebb595672ed7191cba3dd4726a0d90c9a83d4722baa90c8aeb14122bafd1c88e4f432239590488e644720448b0c8135e41204db11c01129c30051d90401484400042f3 (by decide +kernel)

private theorem row505681 : Complete 505681 :=
  complete_of_check 505681 33
    0x3fffd517dfff6aba7ffd4791ffe2557fefd907dfbf89327efd45d1fbe24e476f8bd91cbe3747feed7fadfbb734e7eed4411fba247476e8bbd1cba36d47669ea90d9a7b147269f890c9a7e94722b7ed0c8ae024122b85d1c88d844322362d0488da0472043570c8130a41204c7d1c010e3c30050c10401445400042d7 (by decide +kernel)

private theorem row1029969 : Complete 1029969 :=
  complete_of_check 1029969 37
    0x3fff8a0f7ffe98d8fffbeee1ffeb01ffef91b77fbe96a8fefbe7e1fbeafacf6fbe621dbeaf3c72fabb3ffba4159feea19e3fbaef087eead733dbaee9876ead571cbab4ecf66ba021d9b1898b66ce220d9b42d4726c60a0c9b4264722c4f20c8b41f4122d00d1c890cec322506104893fc472043730c8141141204fd51c010eac300502904013ee400042bb (by decide +kernel)

private theorem row442193 : Complete 442193 :=
  complete_of_check 442193 22
    0xffff576f7ffdadc9fff5727fefda1fdfbf83127efd5addebf82a27afd68d9cbf5d4472f8fad0cbe3f24327a12d0c9a8444322bae1048aec6432239750488e6b43204d950481373430051f5040148b4000429f (by decide +kernel)

private theorem row507729 : Complete 507729 :=
  complete_of_check 507729 25
    0x3fffd4c3dfff6be27ffd4b11ffe2637fefd8b3dfbf83827efd4951fbe25c476f8bf50dbe304472f8ded0cbe38243679efd0c9e7f743669ee10c9a7f04322b825048ae1e432236490488da743204c450481326430050dd040144c40004283 (by decide +kernel)

private theorem row1032017 : Complete 1032017 :=
  complete_of_check 1032017 29
    0x3fff899f7ffea898fffc1af1ffea8affef91477fbea668fefc1721fbea83cf6fc1561dbea7ccb6fc05f0dbe9fec72fa9d70cbe9f0cb67c6c80d9f1c70327c7542d9b3074366cc010c9b2f94322cbc9048b2d643224bad04892cf43204b9104812c843004b7504012c140004267 (by decide +kernel)

private theorem row524113 : Complete 524113 :=
  complete_of_check 524113 22
    0xffff506f7ffd9709fff53347ff89a90ffe271437f8c490dbe30b432f8e250dde5fe03679f350c9e80543669f190c9a7fe4322b841048ae25432236650488dae43204c61048132d430050f904014534000424b (by decide +kernel)

private theorem row1048401 : Complete 1048401 :=
  complete_of_check 1048401 28
    0xfffe156dfffaa963ffed8147ffaa472ffed7a43ffa84f2dfed73437fa8332dbed6c436fa8170cbe9f7cb7796c40dde5cd0b67ae100d9eb990327ae9c2d9ad654366b5790c9ad574322b541048ad34432235250488d2d432035090480d26430034ed0400d1f40003461 (by decide +kernel)

public theorem class849 : ∀ b ∈ extensions 10 10 849, Complete b := by
  have known : extensions 10 10 849 = [849,131921,394065,164689,426833,168785,430929,169809,431953,440145,505681,1029969,442193,507729,1032017,524113,1048401] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row849
  · exact row131921
  · exact row394065
  · exact row164689
  · exact row426833
  · exact row168785
  · exact row430929
  · exact row169809
  · exact row431953
  · exact row440145
  · exact row505681
  · exact row1029969
  · exact row442193
  · exact row507729
  · exact row1032017
  · exact row524113
  · exact row1048401

private theorem row881 : Complete 881 :=
  complete_of_check 881 20
    0xffff593b7ffdb02ffbf78337efde28debf79135afde60d6af79f35aad731d6a83e375a80dcdd6202f5748807add680aedf5802bd3d200b09f5003e5ed000fa5b0003d2a8000f4380001a06 (by decide +kernel)

private theorem row131953 : Complete 131953 :=
  complete_of_check 131953 19
    0x3fffd66adfff6c7bfefe1ffdfbf8c777afe2e5d6bf8b275abe291d6ab6eb75aa14b1d6a04f475881281d680ad1f5802b63d400f89a5003dee8400f2e810048668000f3c8000303a (by decide +kernel)

private theorem row164721 : Complete 164721 :=
  complete_of_check 164721 20
    0xffff5a1b7ffdb3affbf82bf7efe40cdebf8fc35afe3d4d6af8ea75aadc1dd6a857275a8153dd680acae5a02b0f9480f6da1203c6604813b6a5003dd28400f20810049ee8000f27800032da (by decide +kernel)

private theorem row168817 : Complete 168817 :=
  complete_of_check 168817 29
    0x3fffd6a2dfff6d5a7ffd794ffbf816f7efe3109fbf74e77afe2f49ebf78d75afe2d896bf79475abe2bc96af7cf35aadc7f96ab718f5aa162b96a8583e5a22ad79488f58a1223bf6048913565a02af39480f5fa1203c1204813d2a5003d9a8400f0b81004a5e8000f128000334a (by decide +kernel)

private theorem row169841 : Complete 169841 :=
  complete_of_check 169841 32
    0xffff5afb7ffdb849fff5b43fefe007dfbf86227efddc5debf85b27afdf04d6bf85425afdee89cbf790252fde24d6af84d25abdecc94af6c1b5aae2ae96ab89da52adb92948a525a12293b6048ab3a252224e284888ba812245d1948093fa120230604813e0a500251a84008c881004ab280008d68000339e (by decide +kernel)

private theorem row171889 : Complete 171889 :=
  complete_of_check 171889 29
    0x3fffd6dadfff69b27ffd628ffbf7f3f7efe01c9fbf77b37afdfe49ebf77435afdfac96bf76d272fdd4494bf74a212fdcf0d6af7e425abdd9894af666a12bd82e848e4308123ad20848a4998122ad048488874812245ed848087b81204f9e840088281004ace8000890800033ba (by decide +kernel)

private theorem row180081 : Complete 180081 :=
  complete_of_check 180081 21
    0x3fffd6f6dfff6a227ffd644ffbf7def7efe0389fbf58777afe0009ebf5b175afdfc896bf5b8672fd78994bf5e9612fd7c104be40e4127a181048eee24122bb6d0488e7941204e0504012ba800033d6 (by decide +kernel)

private theorem row442225 : Complete 442225 :=
  complete_of_check 442225 20
    0xffff568f7ffdaa49fff5807fefd9e7dfbf81c27efd5e5debf81527afd6a99cbf5db472f8fe50cbe400412f901d0c9e8524127a165048eed44122bb350488e7241204de904014924000422f (by decide +kernel)

private theorem row507761 : Complete 507761 :=
  complete_of_check 507761 22
    0xffff522f7ffdac09fff54147ff89fdffbf61ef7efe08c9fbf53a47ef89e11dbe319436f8c811cbe390432f8e5d04be3a543679f510c9e80c4127a069048ee334122b8b10488db541204cd1040145a40004213 (by decide +kernel)

private theorem row1032049 : Complete 1032049 :=
  complete_of_check 1032049 25
    0x3fff89677ffeb008fffbef31ffe98effef910f7fbeae48fefbed71fbe987cf6fbebb1dbe980cb6fbd4f0dbe91ec72fa5e70cbe910c12fa2bb2d9f1b90367c7380c9f1dc0127c78c048f1ea0122c9610489251412049290401243400041f7 (by decide +kernel)

private theorem row524145 : Complete 524145 :=
  complete_of_check 524145 19
    0x3fffd3e3dfff65527ffd5211ffe28643ff8a350dfe32e436f8c9d0cbe39e412f8eb10dde60503679f6d0c9e8134127a085048ebc30122b8e90488dbc41204ced0401461400041db (by decide +kernel)

private theorem row1048433 : Complete 1048433 :=
  complete_of_check 1048433 24
    0xfffe148dfffac563ffec8c47ffa6572ffec8543ffa4cf2dfec7e437fa4b32dbec77436fa4970cbe917c12fa2d72dde5b8037797502d9eb8b0367ae800c9ebae0127aed4048ebbc0122b1c10488c69412031890400c5b40003151 (by decide +kernel)

public theorem class881 : ∀ b ∈ extensions 10 10 881, Complete b := by
  have known : extensions 10 10 881 = [881,131953,164721,168817,169841,171889,180081,442225,507761,1032049,524145,1048433] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row881
  · exact row131953
  · exact row164721
  · exact row168817
  · exact row169841
  · exact row171889
  · exact row180081
  · exact row442225
  · exact row507761
  · exact row1032049
  · exact row524145
  · exact row1048433

private theorem row1009 : Complete 1009 :=
  complete_of_check 1009 20
    0xffff5c4b7ffdb8ed7ff6ffb5bfdc52d6bf7cb75bbdc9cd6af7c475aad715d6a83dc75a80db1d6202ee74880791d680b4ff5802d5bd200b64f5003ba2d000ef6b000391e8000e4080001c8a (by decide +kernel)

private theorem row132081 : Complete 132081 :=
  complete_of_check 132081 19
    0x3fffd72edfff6eab5ffdc1ad6ff72035afe2add6ef71935abe275d6ab6e475aa1495d6a04ed75881265d680b3af5802d07d400edaa5003b328400e2b810049628000e39800031c2 (by decide +kernel)

private theorem row164849 : Complete 164849 :=
  complete_of_check 164849 20
    0xffff5d2b7ffdbc6d7ff71235bfdc2cd6bf8ee35bbdc10d6af8e735aadc01d6a856b75a81521d680b33e5a02cb39480ebea120385a0481403a5003b168400e1d81004b5a8000e24800034d2 (by decide +kernel)

private theorem row168945 : Complete 168945 :=
  complete_of_check 168945 30
    0xffff5d9b7ffdbf49fff5de35ffdbd897ff5d735bfdbbc96ff5d035afe2a096bf79b75bbdba096ef5c935abe28496af7c835aadc5596ab726f5aa160196a8591e5a22c7b9488ea9a12237ea048913c65a02c979480eb0a1203806048141fa5003ade8400e0881004bca8000e0f80003542 (by decide +kernel)

private theorem row169969 : Complete 169969 :=
  complete_of_check 169969 32
    0xffff5e0b7ffdb689fff5ad35ffdb4c97ff5a635bfdb3096ff59f35afe11896bf7ac252fde08d6ef6c525bbd660d6af7afa5abde9494af594b5aadf2e96ab7c4a52ad716948a3dca1228db2048ab4f252220d684887e181224609948083ca1201fa20481426a500210e84007ef81004be680007fd8000355e (by decide +kernel)

private theorem row172017 : Complete 172017 :=
  complete_of_check 172017 29
    0x3fffd79edfff68d27ffd5f0d7ff67f25ffd5b8d6ff67125bfd580d6bf7d625afdd7c94bf743212fdcd4d6ef66a25bbd564d6af762a5abdd6094af555a12bd43e848e2468123ad74848a2ee8122ad5884887a98122462584807b0812050b684007b781004c0280007c58000357a (by decide +kernel)

private theorem row188401 : Complete 188401 :=
  complete_of_check 188401 30
    0xffff5eeb7ffd8e49fff53d35ffd89097ff52821ffd3f8d6ff61625bfd46886ff4f0213fd36c84bf72e35bbd83c96ef51321bbd3a484ef4d4212bd39684ce0718133992c848e1358123adac848a1e48122ad90848877f812246418480786812051ce840078d81004d36800079b8000373a (by decide +kernel)

private theorem row180209 : Complete 180209 :=
  complete_of_check 180209 19
    0x3fffd7d6dfff69427ffd60cd7ff68625ffd5d4d6ff67825bfd59cd6bf7dd25afd6fd94bf5f7612fd7f904be4154127a19d048eef04122bba50488e8041204e21040130780003596 (by decide +kernel)

private theorem row196593 : Complete 196593 :=
  complete_of_check 196593 22
    0xffff5fcb7ffd9009fff54435ffd8ac97ff52f21ffd414d6ff61d25bfd48486ff4f7213fd38804fe423612fd81504be41c413798f4049e86e41339910048ebd80122bbdd0488e8741204e3d040135b80003772 (by decide +kernel)

private theorem row262129 : Complete 262129 :=
  complete_of_check 262129 20
    0xffff603b7ffd91c9fff54b35ffd8c897ff53621ffd43007fe2b0417f8d0d04fe3c8412f8f0505de628013798bc049e82f413398d8048ebd10122b9210488dd141204d41040139a80003a4a (by decide +kernel)

private theorem row524273 : Complete 524273 :=
  complete_of_check 524273 21
    0x3fffd38fdfff64e27ffd5481ffe29443ff8a8907fe2a9437f8cd505fe33c413f8ee904be3b34377983005de61301379868049e82841339884048ebca0122b9050488dc341204d090401468400041bf (by decide +kernel)

private theorem row1048561 : Complete 1048561 :=
  complete_of_check 1048561 24
    0xfffe084dfff9df53ffe77647ff9dbd2ffe76843ff9d8507fe75a4b7f9d4d0dfe74c417f9d1504fe73e412f9cdd2dde5bf0377976c05de5e2013797a4049e730413397c0048e72941229c89048871b41201c51040070d40001c19 (by decide +kernel)

public theorem class1009 : ∀ b ∈ extensions 10 10 1009, Complete b := by
  have known : extensions 10 10 1009 = [1009,132081,164849,168945,169969,172017,188401,180209,196593,262129,524273,1048561] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1009
  · exact row132081
  · exact row164849
  · exact row168945
  · exact row169969
  · exact row172017
  · exact row188401
  · exact row180209
  · exact row196593
  · exact row262129
  · exact row524273
  · exact row1048561

private theorem row3 : Complete 3 :=
  complete_of_check 3 29
    0x3fff84e8ffbe1413fcf853cffba1483fce8558ff3215d3ecc85acff301643ecc05c8ff201793ec80600fe201873e880638f22017b748805b5ff001953ec00670fe001a33e8006a8f2001b1348006e0fc001bf3e000718f0001cd34000750e0001db30000788800012940000052 (by decide +kernel)

private theorem row524291 : Complete 524291 :=
  complete_of_check 524291 26
    0xfffeb6a7fefac3dff3ea9f7feeac59ff3aaa67fccaab5fb32a2f7fcc0b2dfb301b37fc80b11fb201ac7f880af5fa201a57c88065dff0022cbec00d82fe00233be800d9ef20035f3f0008eaf8002e13c000b68e0002d318001dcd20006f540001919 (by decide +kernel)

private theorem row786435 : Complete 786435 :=
  complete_of_check 786435 26
    0xfffebdcbfefb132ff3ed10bfeeb22eff3ad80bfccb7defb32ded3fcc0babfb301cf7fc80b81fb201c87f880b65fa201c17fc0070efb002dbbf80072afa002e2bf0007467c00deffe000ba67800df6da0035f92800d0e580032252000c4a40002f69 (by decide +kernel)

private theorem row917507 : Complete 917507 :=
  complete_of_check 917507 18
    0xfffe872ffefa5d7ff3ea71ffeea663ff3aa94ffccaac3ff302ceffc80d6bfe203d8ffc00436fe00114bf00046e7c00de8cf0037872c010208a0041872000fa4c0003bd7 (by decide +kernel)

private theorem row851971 : Complete 851971 :=
  complete_of_check 851971 26
    0xfffebd5bfefb116ff3ed09bfeeb212ff3ad79bfccb7c2fb32ea6bfcc074bfb301e0ffc808effb201d67fc006f27f00766fec00b527b00774df40320f7900c8ada403efa2900fb79f0035e37800d7fda0041b6280105ad8003ee72000f9dc0003bbb (by decide +kernel)

private theorem row983043 : Complete 983043 :=
  complete_of_check 983043 20
    0xfffe833ffefa433ff3e9ecffeea4dbff3aa16ffcca8cbff301b6ffc8089bff001069fc01d477d00c7ccf4031d72d00f558a403ec27c00d71cf0035ab2c010198a00414f2000f96c0003b9f (by decide +kernel)

private theorem row860163 : Complete 860163 :=
  complete_of_check 860163 37
    0x3fffaf3a7ffe724ffefb0fa7fbe683ffcfb40a7f3e675ffeeb1f67fba5b8ffceb5ca7f3a5b1ffccb7a67f325aafeccba7e7b325a3ffcc04737f3001dfecc04ab7b3000fdfc418e77b10647df442f537910bdbda443bce2910ee59fc01ba37b006f6df4031137900c4bda403e8a2900f949f0034237800d0fda00417e280105198003ecb2000f8fc0003b83 (by decide +kernel)

private theorem row991235 : Complete 991235 :=
  complete_of_check 991235 30
    0xfffe82cdfff9cafffbe905dfef9a63ff3e9e5dfcf9a47ffba92fdfee9753ff3aa0fdfce9737ff32a2bdfcc971bff30100dfcc00e77f10624df442f373d10bc6cb4438da2910ed79fc01b4f7d00c3dcf4030db2d00f398a403e1a7c00d01cf0033eb2c00ffd8a00412a2000f88c0003b67 (by decide +kernel)

private theorem row861187 : Complete 861187 :=
  complete_of_check 861187 37
    0x3fffaf1e7ffebc0bfefb0de7fbec10ffcfb3ee7f3ec02df4fb3d2ffbac769feeae2fff3ad6b9fceae137d3ad64bfccb78a7f32b7dfeccba627b32b76df4cb76e7932e919f44b7527912e8a9a44ba0e2912e7c9f44392e7910efa9a443bb22910ede9f403d3a7900fa99a403e6e2900f8d9f00404a78010669a0041622801045d8003eaf2000f81c0003b4b (by decide +kernel)

private theorem row992259 : Complete 992259 :=
  complete_of_check 992259 33
    0x3fffa0977ffebb9bfefa3fb7fbec1effcfa77b7f3ec17df4fb3b6ffba928dfeeae83ff3aa08dfceae677d3ad5dbfcca8937f32b92df4cb7367d12dc68f44b6fe2d12db88a44b9d67d10e448f4438f62d10e2f8a443b427d00f478f403d022d00f328a403dfe7c0100b8f0040122c00ff68a00410e2000f7ac0003b2f (by decide +kernel)

private theorem row996355 : Complete 996355 :=
  complete_of_check 996355 30
    0xfffe817dfffaecaffbe8f0dfefb0c2ff3e9d0dfcfb0977d3ece68f4fb346ffba91adfeeaebbff3a9fadfceae9f7d3ad568f4eb53e3d1ad488b46b5063d12db18b44b6aa2912e6e8f4438a22d10e218a443b263d00f2b8b403c922900f788f003fbe2c00fe88a0040f22000f73c0003b13 (by decide +kernel)

private theorem row1029123 : Complete 1029123 :=
  complete_of_check 1029123 31
    0x3fff9f7f7ffeba48fffae3effbe8aadfefb08a3fbec148f6fb0363d3ecb5bfeea2e37fbabb5cfeeaef33dbac6f8f4eb4ce3d9ac688b66b1863d1ad2c8b46b4963d12d9c8b44b6562912e608f44384e2d10e0c8a443aee3d00f168b403c3e2900f6a8f003f6a2c00fd38a0040d62000f6cc0003af7 (by decide +kernel)

private theorem row998403 : Complete 998403 :=
  complete_of_check 998403 21
    0x3fffa0277ffebabbfefa38b7fbec29bfcfa70b7f3ecdf9f4fb3623d3ecca8b4fb30e2d1ecbc8b46b4ea2d12da38a44b99e2d10e1a8a443b0a2d00f1d8a403dc62c00fe18a0040c32000f65c0003adb (by decide +kernel)

private theorem row1031171 : Complete 1031171 :=
  complete_of_check 1031171 24
    0xfffe7d1dfffae763ffeb88bfefa2737fbec1b8fefb01a3dbebff8b6fafe23d3ecae8b4fb29e2d9ebf18b47b2822d9ac5a8b46b47a2d12d8e8a44b9662d10e058a443ad22d00f088a403d8e2c00fcc8a0040ba2000f5ec0003abf (by decide +kernel)

private theorem row1047555 : Complete 1047555 :=
  complete_of_check 1047555 22
    0xfffe7a7dfffae5a3ffeb818bffadea2dfeb738b6fafaa2d3ec998b7799482d9ebe38b47b24a2d9ac538b46b45e2d12d878a44b94a2d10dfe8a443ab62d00f018a403d722c00fc58a00409e2000f57c0003aa3 (by decide +kernel)

public theorem class3 : ∀ b ∈ extensions 10 10 3, Complete b := by
  have known : extensions 10 10 3 = [3,524291,786435,917507,851971,983043,860163,991235,861187,992259,996355,1029123,998403,1031171,1047555] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row3
  · exact row524291
  · exact row786435
  · exact row917507
  · exact row851971
  · exact row983043
  · exact row860163
  · exact row991235
  · exact row861187
  · exact row992259
  · exact row996355
  · exact row1029123
  · exact row998403
  · exact row1031171
  · exact row1047555

private theorem row515 : Complete 515 :=
  complete_of_check 515 24
    0xffff4ea3fefd3c4ff3f4ff3feed3e0ff3b5063fccd434ff302af7fc80aa1fe202a177880a31d62027074880599ff00757bf801d7ade00934f5802853d200a30ff001d96dc00c82b50035ded000deeb0003a928000e9ac00016a2 (by decide +kernel)

private theorem row131587 : Complete 131587 :=
  complete_of_check 131587 24
    0xffff729bfefe259ff3f83b7feed953ff3b65bffccd98bff30495ffc8122dfe20484778811d9d62045a7fc01b66fe006e0b780242bd6009eaff001b9edc00c43a7003d37d400d07a5004047840111a810046a68000e93c0002dee (by decide +kernel)

private theorem row393731 : Complete 393731 :=
  complete_of_check 393731 20
    0xffff609ffefd912ff3f62fbfeed522ff3b533bfccd426ff302b2ffc80d17fe203caf7880f0fff0062abf8018c6de00831ff0018e2dc00bd3a700392b1c00dd3c3004d4b0401394c0003a33 (by decide +kernel)

private theorem row918019 : Complete 918019 :=
  complete_of_check 918019 19
    0x3fff9083ffbe470bfcf9152ffba286bfce89aaff32159bfcc0582ff20095bf88023aff0002cbf800096fc0001e9f0016ae3c00b7e8700376b2c011ac83004d67040138dc0003a17 (by decide +kernel)

private theorem row983555 : Complete 983555 :=
  complete_of_check 983555 20
    0xfffe3c5ffef91deff3e45bbfee8a36ff3a271bfcc859eff3016ebfc80272ff000339fc017027d005b98f402e322d011ba9f0016ca3c00b858700358f2c011b383004c170401386c00039fb (by decide +kernel)

private theorem row991747 : Complete 991747 :=
  complete_of_check 991747 29
    0x3fff8edf7ffe732ffef93667fbe6b4ffcf92f67f3e6adffee8cba7fba605ffce8c4a7f3a5feffcc88227f325f7ffcc033f7f3006ddfc417cf7d107258f442eff2d111eddfc01a2e7d006848f4030462d0121c9f0019da3c00c03870033cf2c0120e83004ae3040137fc00039df (by decide +kernel)

private theorem row992771 : Complete 992771 :=
  complete_of_check 992771 31
    0x3fff8ec37ffe8b4bfef934a7fbe8a6bfcf92da7f3e8989f4fa246ffba3279fee9f6eff3a30b9fce9f367d3a7c6bfcc88067f327a39f4c9e727d127178f44b1962d1324d9f441c7a3d10c6c8b4449527d0067d8f40302a2d012159f0019be3c00bfc870042362c01207830052430401378c00039c3 (by decide +kernel)

private theorem row996867 : Complete 996867 :=
  complete_of_check 996867 28
    0xfffe3a2dfffa45affbe523dfefa3b2ff3e50a9fcfa37a7d3e8d78f4fbc4effba39e9feea04eff3a3899fcea0167d3a7fe8f4eb8423d1ad998b46cc623d12d298b44cb2e3d10d308b444b4a3d00cb28b4049de3c00cab870042a62c01270830052270401371c00039a7 (by decide +kernel)

private theorem row1029635 : Complete 1029635 :=
  complete_of_check 1029635 29
    0x3fff8caf7ffe9248fffb1cbffbe4d6dfefa3ea3fbec33cf6fbcf63d3ef28bfee8eb27fba8218feeaf0f3dbae3a8f4eb8963d9adbc8b66ccee3d1adae8b46ccb63d12d458b44cb9e3d10d4c8b444bba3d00cce8b404a4e3c00cc7870042fa2c0128c8300520b040136ac000398b (by decide +kernel)

private theorem row998915 : Complete 998915 :=
  complete_of_check 998915 18
    0xfffe38ddfffa7daffbe50edfefa732ff3e569dfcfa6fa7d3e9b78f4fbf5e2d3f0fccb47ce702d1b43e8b44cfe22d113ff8b404eca2c013ab830051ef0401363c000396f (by decide +kernel)

private theorem row1031683 : Complete 1031683 :=
  complete_of_check 1031683 21
    0x3fff8c3f7ffea048fffb59fffbe4badfefa76a3fbecf7cf6fc0062dbf10acf4fbfb22d3f103cb67c7c42d1f25a0b66d1862d1b4538b44d0522d1141b8b404f3a2c013c7830051d3040135cc0003953 (by decide +kernel)

private theorem row1048067 : Complete 1048067 :=
  complete_of_check 1048067 19
    0x3fff88177ffea208fffb77b2ffee94cb7fc5552dbf14e4b4fc51d2dde6590b67af982d1ec950b66c1dc2d1b0930b44c32c2d111404b4044e52c01132430044ad040112440003937 (by decide +kernel)

public theorem class515 : ∀ b ∈ extensions 10 10 515, Complete b := by
  have known : extensions 10 10 515 = [515,131587,393731,918019,983555,991747,992771,996867,1029635,998915,1031683,1048067] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row515
  · exact row131587
  · exact row393731
  · exact row918019
  · exact row983555
  · exact row991747
  · exact row992771
  · exact row996867
  · exact row1029635
  · exact row998915
  · exact row1031683
  · exact row1048067

end LeapsInBounds.Proofs.AffineGeneralSeven
