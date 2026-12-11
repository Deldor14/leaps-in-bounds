module

public import LeapsInBounds.Proofs.AffineGeneralSeven.Witness
import Mathlib.Tactic

/-! # Relabeling certificates for six-line prefixes

Each entry records the fifteen new signs, the index of a representative
and the signed permutation carrying it to the full word. Lean checks
all relabelings as well as equality with the admissible suffix spectrum. -/

namespace LeapsInBounds.Proofs.AffineGeneralSeven

private theorem row14 : Complete 14 :=
  complete_of_check 14 24
    0xfffe7063eff9c34fb7e7143edd9c6cfb747223edc1ca4fb305f07ed81cc0fb205e97e881789f2205db748816fdfb407373ec01cf8fa007453c801d30d2007533e001d68f00076134001da0e00076f30001dd8800077d00000212 (by decide +kernel)

private theorem row524302 : Complete 524302 :=
  complete_of_check 524302 21
    0x3fffc1befbff4683edfcd08fb76dc33edd3904fb70bca7ecc1885fb608283ec81869fa206137c881831fb403b33ec00ee8fa0033c3c800cd4f8002a93c000a88e00029418005549200164e4000538e (by decide +kernel)

private theorem row786446 : Complete 786446 :=
  complete_of_check 786446 20
    0xfffee92feffce6bfb7f3503eddb744fb74e483edc2f45fb306367ed820bcfb2062f7e8818a1fb403c13ec00f20fa003433e000ac0780150c5a0054d928016325800552d20016474000580f (by decide +kernel)

private theorem row851982 : Complete 851982 :=
  complete_of_check 851982 22
    0xfffeddcfeffcd6ffb7f38f3eddba1cfb74ef73edc2f61fb306447ed821b8fb2063d7ed010707b416053ec0108c7b014e25e4053dd69015214a40587578015055a0054bd280162b580055112001640400057f3 (by decide +kernel)

private theorem row868366 : Complete 868366 :=
  complete_of_check 868366 19
    0x3fffb597fbff307fedfce20fb76e803edd3ba4fb70ef03ed8219cfb404151ed057f86b415f71a5056fc29417dd5a40559d29016785a0055d528016865800560d2001694400057d7 (by decide +kernel)

private theorem row860174 : Complete 860174 :=
  complete_of_check 860174 30
    0xfffedcedfff9e6ffbff34ddeff9e37fb7f473dedf9e1bfb771901edd9dfffb74b645edd0793fb70b6b5edc04d7fb3064b5ecc01c77b514e5dec4535179114e95a44544d291160f5ed05cb97b014db5e4053c1690151a4a40585978014fe5a0054a12801624580054f52001639400057bb (by decide +kernel)

private theorem row876558 : Complete 876558 :=
  complete_of_check 876558 29
    0x3fffb57b7ffe7c5feffcc037bfe7b7fedfd0b77b7e7b0feddc6247b767a9fedd2d597b742eefedc2d757b70246ded4543f6b51555da545d612951762da445565291166a5ed05cd56b417435a505d7d29417d65a40558129016715a0055b9280167f580055f1200168d4000579f (by decide +kernel)

private theorem row878606 : Complete 878606 :=
  complete_of_check 878606 32
    0xfffed57dfff9ff7fbff2f9deff9fbf6bfe843fedfd09b7b7e7e8dadfa0f3fb771821edd9f876b76835fedd2d3d7b7436cdadd0f736b555c5da555f1329557cbdad4565369517a54a545ebf69115984a445b156b417825a505eb129418465a40567d29016cc5a00569928016d3580056b520016da40005783 (by decide +kernel)

private theorem row879630 : Complete 879630 :=
  complete_of_check 879630 30
    0xfffed50dfffb83ffbff2f2deffb8236bfeeb7fedfd07f7b7ee01dadfbac3697eb25beddc4f07b76dfadaddbaa76976b1e9a55964629565801a555c9a29557151a545f2129518a15a44572529116e85a505e6c29418a85a40574129016ef5a00575d28016f65800577920016fd40005767 (by decide +kernel)

private theorem row883726 : Complete 883726 :=
  complete_of_check 883726 20
    0xfffed34dfffb893fbff2d6deffb8776bfeec5fedfd00f7b7ee16dadfbafb697eb2c8a5facce295e5480a5595ac29557000a54639d29117044a5063b9290170b4a005c4920016f1c000574b (by decide +kernel)

private theorem row916494 : Complete 916494 :=
  complete_of_check 916494 19
    0x3fffb1c37ffee39feffc9637bfee2bdaffbb332bfeedaca7fad06297eb3a8a779264295e4ed0a55949429556e40a54627429117194a5062ac29017204a005c1b20016eac000572f (by decide +kernel)

private theorem row1047566 : Complete 1047566 :=
  complete_of_check 1047566 20
    0xfffe722dfffb9033ffee47cbffbbdb2bfeee8cb7fad9229feb568a5fad3e2dde1e40a778bb8295e36c0a558f7029555c50a545f1029117274a505f2c2901714ca005bff20016e3c0005713 (by decide +kernel)

public theorem class14 : ∀ b ∈ extensions 10 10 14, Complete b := by
  have known : extensions 10 10 14 = [14,524302,786446,851982,868366,860174,876558,878606,879630,883726,916494,1047566] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row14
  · exact row524302
  · exact row786446
  · exact row851982
  · exact row868366
  · exact row860174
  · exact row876558
  · exact row878606
  · exact row879630
  · exact row883726
  · exact row916494
  · exact row1047566

private theorem row142 : Complete 142 :=
  complete_of_check 142 24
    0xfffec543effb16cfb7ec623eddb1a4fb74c703edc2ef1fb60bb57cd82eb9f260ba074982e2df2205d4748816e1fb408b5bcd0245ef240925b49031dcf20092cb48031f8f000933b4003214e000995b00032308000b15c0000522 (by decide +kernel)

private theorem row524430 : Complete 524430 :=
  complete_of_check 524430 19
    0x3fffc1dafbff4613edfccecfb76dbc3edd38e8fb70bc37ed82084f3608133c981f6cf2206057ed00eb0f34039e3c900c9cf20032e3c000a34e000286180055202001655400053e2 (by decide +kernel)

private theorem row16526 : Complete 16526 :=
  complete_of_check 16526 25
    0x3fffc1f6fbff2433edfc928fb772513edd4960fb711ea7ed8478df3611dc7c984739d2611b97ed022baf340910b8d025e6f24091eb4903d4ee240980b0903ebae040987b0103ed68040ae4c010110ee00098eb0003ef28000b00c0000966 (by decide +kernel)

private theorem row540814 : Complete 540814 :=
  complete_of_check 540814 22
    0xffff084beffd168fb7f3343eddb6d4fb74e2c3edc38ccfb6081a3cd82030f2607d43ed00e94f34039738d00e40f24032038900c64e040278181054e820418234010587ae00027f1800550420016b04000548a (by decide +kernel)

private theorem row606350 : Complete 606350 :=
  complete_of_check 606350 20
    0xffff08bbeffd248fb7f37a3eddb9c8fb74ecd3edc3b50fb608593cd82148fb404073cd01000e3403f918d0576c61415aa0850605560415790810607100416799800560020016a9400055a2 (by decide +kernel)

private theorem row868494 : Complete 868494 :=
  complete_of_check 868494 21
    0x3fffb3d7fbff2bafedfce04fb76e793edd3b6cfb70ee23ed82180fb4040e1ed057c06b415e918d0578869415b80a505fc961415b10850600160415870810603900417de9800564520016a2400056f7 (by decide +kernel)

private theorem row876686 : Complete 876686 :=
  complete_of_check 876686 29
    0x3fffb3bb7ffe890feffcacf7bfe882fedfcf9f7b7e87bfeddc5ec7b76874fedd2d057b74499fedc2d217b70430ded4582f6b51666da545d9929517e45ed05cf16b4174a58d05d45694176d4a505fad614177448505fe5604177b4810601d00417f398005629200169b400056db (by decide +kernel)

private theorem row878734 : Complete 878734 :=
  complete_of_check 878734 32
    0xfffece7dfffa35bfbff2acdeffa3236bfe946fedfcf837b7e8c1dadfa4fffb771741edda2eb6b76938fedd2ce97b744eddadd14976b556e4da55627729558abdad45b0769517b34a5461356b4178958d05e4169417ba4a50615161417c14850616d6041771081061890041801980056d120016e1400056bf (by decide +kernel)

private theorem row879758 : Complete 879758 :=
  complete_of_check 879758 29
    0x3fffb34b7ffef12feffca5f7bfef0bdaffbd9bfb7f3d2dedfbc136b7ef5fda5faaf2fb771351eddbbf76b76f58da5daad669565838a55962a69557188a555c7e69517cf4a5462bd69417940a5062d9614178d085062f5604174e0810631100418169800579520016d5c00056a3 (by decide +kernel)

private theorem row883854 : Complete 883854 :=
  complete_of_check 883854 20
    0xfffecb6dfffbc9ffbff27bdeffbc836bfef74fedfcedb7b7ef19dadfbdb7697eac38a5fab2a295e54f0a5595c829557070a5463a829418f5485063f12041903401060ae20016cec0005687 (by decide +kernel)

private theorem row916622 : Complete 916622 :=
  complete_of_check 916622 19
    0x3fffb03b7ffef3cfeffc8677bfef2edaffbdef2bfef89ca7fab62297ead18a779280295e4f40a5594b029556eb0a54629029418b2085062e420418c7001061fe20016c7c000566b (by decide +kernel)

private theorem row1047694 : Complete 1047694 :=
  complete_of_check 1047694 20
    0xfffe681dfffbd0f3ffef4acbffbe972bfef97cb7fac2629feaf48a5fabb62dde1eb0a778bd4295e3730a558f8c29555cc0a545e7d294179848505e45204178a40105e0d20016c0c000564f (by decide +kernel)

public theorem class142 : ∀ b ∈ extensions 10 10 142, Complete b := by
  have known : extensions 10 10 142 = [142,524430,16526,540814,606350,868494,876686,878734,879758,883854,916622,1047694] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row142
  · exact row524430
  · exact row16526
  · exact row540814
  · exact row606350
  · exact row868494
  · exact row876686
  · exact row878734
  · exact row879758
  · exact row883854
  · exact row916622
  · exact row1047694

private theorem row174 : Complete 174 :=
  complete_of_check 174 28
    0xfffed183effb47cf3fed3b3edfb498f37ed423eddb4b4f376d493edd34d0f374d503cd9355cf264d5e34993594f360ba77c982e65d260b847c881735d2205b17cd027def240a05b49035b0f200a0cb48035ccf000a13b40035e8e000a91b00036048000aa5c000055a (by decide +kernel)

private theorem row524462 : Complete 524462 :=
  complete_of_check 524462 22
    0xffff092beffd14cf3ff43e3edfccb4f37f3183eddb6b8f376d993edd3894f374e103cd91ff8f2647c63cd82014f2607cd3c8817f9f3403893c900c2cf2003123c0009c4e00026a180054cc200165c4000541a (by decide +kernel)

private theorem row16558 : Complete 16558 :=
  complete_of_check 16558 29
    0x3fffc266fbff2c13cffcb74fb7f2c83cdfcb90fb772cf3cddcbacfb752d63cdd4bc8f3652f93c994c00d2653073cd84755f2611c7749846c9f3409f0b8d029d6f2409feb490405ee240a7cb0904157e040a83b01041738040a66c0101146e000a8ab00041ae8000a89c000099e (by decide +kernel)

private theorem row540846 : Complete 540846 :=
  complete_of_check 540846 25
    0x3fffc282fbff44c3cffd0dcfb7f3263cdfcc44fb76da73cddb648fb74e1e3cdd3824f3647f03c991ee0f3607f73c981efcf34038238d00decf24030438900bf4e04025c181054942041838401058b2e000263180054b020016be400054c2 (by decide +kernel)

private theorem row606382 : Complete 606382 :=
  complete_of_check 606382 22
    0xffff0a7beffd22cf3ff47d3edfcdccf37f3653eddb9acf376e5d3edd3b18f374eb83cd92110f36084b3cd00fc8e3403eb18d0575061415a3085060a9604156b081060c50041687980055c820016b7400055da (by decide +kernel)

private theorem row18606 : Complete 18606 :=
  complete_of_check 18606 37
    0x3fffc2bafbff3ee3cffd028e3ff0eabedfcfd4f37f41138dfc372fb773fc3cddd060e3770cebedd500cf37541f38dd44f3f36542638d9460bf26542d34994e23e265189f0993a03e344b4eb8912d56c244ee9f8112d72c044ef0e011219f0044415f8d02bb2e240af3b0903e63e040afab0103e7f804096ac01011b6e000b01b0003eef800098dc0000a0e (by decide +kernel)

private theorem row542894 : Complete 542894 :=
  complete_of_check 542894 33
    0x3fffc2d6fbff4453cffd0c0e3ff0e3bedfcc7cf37f30a38dfc356fb76da03cddb62ce376d843edd385cf374e0238dd37ecf3647e938d91f88f2647b138991ea8e34436d38910bbce044247181154402045734801157fbe34037438900bd8e04024e1810545c204189340105906e0002551800547820016abc0005516 (by decide +kernel)

private theorem row608430 : Complete 608430 :=
  complete_of_check 608430 32
    0xffff0bcbeffd210f3ff47638ffc4a6fb7f36c3cdfcd78e37f122beddb990f376e5638ddb93cfb74ebf3cdd3ac4e374eaa3cd920f4e36483638d10f7463455c6185156542145781981155582045742801157dfe3403e418d05734614159c085061f9604155d0810623100416959800559020016a4c0005612 (by decide +kernel)

private theorem row616622 : Complete 616622 :=
  complete_of_check 616622 35
    0x3fffc327fbff4c0fcffd332e3ff16898ffaca7fb7f4ca3cdfd316e37f16198dfac8bfb771663cddc57ce37715a98ddac6ffb74b2c7cdd2c95e374b1e58dd1645635572658555f1e215579bd8d15f1461457a488515eae604575788115d7a00455bfd8d05e7961417a9085061dd604175c0810621500416a398005709200169dc000564a (by decide +kernel)

private theorem row878766 : Complete 878766 :=
  complete_of_check 878766 39
    0x3fffb3677ffe9b6feffca7b7bfe9a8daffa90b63feac0fedfcf677b7e9a1dadfa8ef637eab9feddc5b47b7699adadda8d36376ab2fedd2ccd7b74548dadd15af6374580dad55c036355715da55639a29558ed9855628221558a798d15f3061457b008516116604576308115f5600457dc98d05e5d61417b7085061a5604176a081061c1004180f980056ed2001696c0005617 (by decide +kernel)

private theorem row617646 : Complete 617646 :=
  complete_of_check 617646 32
    0xffff0c2feffd21af3ff36eb8ffb99a63feec1bedfd1e2f37f360b8dfb962637eeb3985fa0fefb771273cddc480e376e5198ddbab2617683898558f7e21563e69855572221555cf9851565e214559e98115562204555f8011559a614177f085061ef60417400810622700416aa980057e9200168fc00055fb (by decide +kernel)

private theorem row879790 : Complete 879790 :=
  complete_of_check 879790 39
    0x3fffb32f7ffefd6feffca437bfefcfdaffc0c763fef70bedfcf2f7b7efc8dadfc0b6637ef629a5fa8fa617e942beddc4b87b76fc1daddc09a6376f5b9a5da8de617693b9a5595ba2956575985594a2215652f9a555c0e295570a98555b9e21556ee98515b1221456cb981159a62045670801159de61417860850632d604174708106349004181d980057b12001688c00055df (by decide +kernel)

private theorem row621742 : Complete 621742 :=
  complete_of_check 621742 22
    0xffff0adfeffd236f3ff375b8ffb9b663feec8bedfd1fef37f367b8dfb97e637eeba985fa11a217e84d88578fd221563ed8855575a21455a5881155b600455748850609f204182ec0105ae22001681c00055c3 (by decide +kernel)

private theorem row883886 : Complete 883886 :=
  complete_of_check 883886 28
    0xfffecafdfffbfaffbff274deffbf936bff03b98ffbddefb7f3afdedfbf776b7f03498dfbda6697ea458a5fa932617e949885fa542295e556085794f6295657c885594da295571188555bd621456d2881159fa0045685885063fc204190a401060ca200167ac00055a7 (by decide +kernel)

private theorem row654510 : Complete 654510 :=
  complete_of_check 654510 20
    0xffff091feffd252f3ff37cb8ffb9d263feecf88ffbb5a21fe85b885fa15221de4098857900a21563fb8855577621455ac881155ee00455828850604b2041819c0105a9b2001673c000558b (by decide +kernel)

private theorem row916654 : Complete 916654 :=
  complete_of_check 916654 28
    0xfffec00dfffc003fbff20bdeffbfcb6bff0428affc12663fef7e88ffbe1629fea5a887fa57a297ea53885fa55e29de4a70877930c295e4fb0857944029565330855951229556f208555bf221456d988115a3200456938850630020418ce00106236200166cc000556f (by decide +kernel)

private theorem row1047726 : Complete 1047726 :=
  complete_of_check 1047726 28
    0xfffe673dfffc01f3fff00ecbffc18b2bff054c8ffbebe2dfea998a7fa9f621fe9818a5fa9da217e97a8b7787c829de2fc08778c60295e37a08578e3c29563ea08558fe029555d30855576821455e1081157a000455f608505d49204174b40105d112001665c0005553 (by decide +kernel)

public theorem class174 : ∀ b ∈ extensions 10 10 174, Complete b := by
  have known : extensions 10 10 174 = [174,524462,16558,540846,606382,18606,542894,608430,616622,878766,617646,879790,621742,883886,654510,916654,1047726] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row174
  · exact row524462
  · exact row16558
  · exact row540846
  · exact row606382
  · exact row18606
  · exact row542894
  · exact row608430
  · exact row616622
  · exact row878766
  · exact row617646
  · exact row879790
  · exact row621742
  · exact row883886
  · exact row654510
  · exact row916654
  · exact row1047726

private theorem row190 : Complete 190 :=
  complete_of_check 190 27
    0x3fffb620fbfed8f3cffb690fb7ed963cdfb6acf27edb93eddb674f376db23c9db700f266dc73499b754f264dce34993770f260b9274982df5f2205c6748816a9f240a21b490378cf200a28b48037a8f000a2fb40037c4e000aadb00037e08000aacc0000576 (by decide +kernel)

private theorem row524478 : Complete 524478 :=
  complete_of_check 524478 20
    0xffff0cabeffd050f3ff3f83edfcb9cf37f2cb3c9fc934fb76d453cddb4a4f276c653c999c5cf26479c3c981e8cf2205f77c900804f2002083c00059ce00015918005424200166340005436 (by decide +kernel)

private theorem row16574 : Complete 16574 :=
  complete_of_check 16574 27
    0x3fffc346fbff30e3cffcc8cfb7f3153cdfcca8f27f3383eddcc70f3773313c9dccfcf2673463499cd50f26534d34994d6cf2611c0749846adf240a1ab490407ae240a98b090418fe040a9fb01034328040a6dc0101162e000aa6b00035f28000a90c00009ba (by decide +kernel)

private theorem row540862 : Complete 540862 :=
  complete_of_check 540862 22
    0xffff0d8beffd034f3ff3f13edfcb80f37f2c43c9fc918fb76d3e3cddb488f276c5e3c999c40f26478e3c981e54f2401fa389007cce04014b181053ec204183f401058cee000152180054082001657c00054de (by decide +kernel)

private theorem row18622 : Complete 18622 :=
  complete_of_check 18622 38
    0xffff0dfbeffd0d0f3ff44938ffc2e6fb7f43b3cdfd140e37f0a4bc9fd178e27f088beddd108f37745738ddc25af277465389dc1eaf26746c3499ce5be267073b099ba3bf26547334994e3fe265190f0993a1fe244b63b0913bdfe044b6ab0112f62804486ec0111073e240b08b0903e9be040b0fb01031228040971c01011d2e000b16b000321e8000994c0000a2a (by decide +kernel)

private theorem row542910 : Complete 542910 :=
  complete_of_check 542910 32
    0xffff0e6beffd018f3ff3ea38ffc2cafb7f2d93cdfcaf4e37f09dbc9fc8fce27f081beddb4dcf376d1b38ddb450f276c57389db140f26670938999c08f26478738991e00e2441e5381104d860454e608115cb60045605f89007b0e04013d181053b4204189a40105922e000144180053d02001650c0005532 (by decide +kernel)

private theorem row19646 : Complete 19646 :=
  complete_of_check 19646 38
    0xffff0edbeffcf0af3ff287b8ffb30afb7f3a6bcdfc9aee37eca6bc9fc80ae27ebf7b81f99aafb7739fbcddc976e376c98bc9dc7d2e276be9b81d9972f2671a0b499c69ee266b72b099ade6e06659fb019969ae04600bb011804a804601980118226e04464bb0111912804463d8011108fe0406fab0101bce80406ec8010120ae000778b0001dc6800076a80000a62 (by decide +kernel)

private theorem row543934 : Complete 543934 :=
  complete_of_check 543934 35
    0x3fffc3ebfbff3bbbcffca02e3fecbbbedfc9f8f37f264b8dfb27ef27f1fbb89fafc2e07e663beddb2e4f376c9d38ddb246f276bee389daf8ae076655bc999984e26665338199662e046004981181d2204607b8011820ae0440721811534e20454da80115386e0400791810536020418e04010593ee0000801800537c2001649c000554e (by decide +kernel)

private theorem row552126 : Complete 552126 :=
  complete_of_check 552126 32
    0xffff0ecfeffd022f3ff2dbb8ffb4e6fb7f3ecbcdfcafee37ed1dbc9fc906e27ec59b81f9c2e607e789beddc2c0f37709b38ddb45af27707f389db14ae076704981d9e0a60561e7881587ba6046138881184fe0046146981153a220454ef801153da604172b0810625f0041656980058212001642c000551b (by decide +kernel)

private theorem row617662 : Complete 617662 :=
  complete_of_check 617662 33
    0x3fffc2effbff447bcffcc86e3feda298ffb866fb7f432bcdfcc32e37ed8d98dfb812617e7eb981f9ecefb770e13cddc34ce376d8698ddb7f661767e4981d9eb2615636f88558dda60562f188158be260462498811894200462579811544a20455198011548260417320810624300416b198005805200163bc00054ff (by decide +kernel)

private theorem row879806 : Complete 879806 :=
  complete_of_check 879806 38
    0xfffecc4dfffc3eefbff289deffd29b6bfefe098ffbc72fb7f3c4dedfd28a6b7efcb98dfbc1e697e9a4985fa312607e87ebeddc3bc7b7749b9addbf126376f009a5da67661768bd981da1de695654b8a55954a61564f0885593de605649c8815928e6046433881190ea00464419811583a2045615801158726041739081063650041824980057cd2001634c00054e3 (by decide +kernel)

private theorem row556222 : Complete 556222 :=
  complete_of_check 556222 22
    0xffff0defeffd03ef3ff2e2b8ffb502fb7f3f3bcdfcb1ae37ed24bc9fc922e27ec60b81f9c4a607e790881f9e5e205e1fc881587d6204614d8011855220454fd80115412204183cc0105976200162dc00054c7 (by decide +kernel)

private theorem row621758 : Complete 621758 :=
  complete_of_check 621758 25
    0x3fffc29bfbff44ebcffcca2e3feda998ffb882fb7f439bcdfcc4ee37ed9498dfb82e617e7f2885f9fe6607e7ba881f9f06215e38488178c1a215637d88158bfe204625e801189962045527801154ba2041835c0105afe2001626c00054ab (by decide +kernel)

private theorem row883902 : Complete 883902 :=
  complete_of_check 883902 30
    0xfffeca8dfffc40afbff26ddeffd2c26bfefe798ffbc8efb7f3a8dedfd2a66b7efd298dfbc3a697e9ab8a5fa6ca617e8cb885fa34a607e885881fa232295e56088579416205e4b18a55956621564fe881592aa20464488011913e2045623801158aa2041911401060e6200161fc000548f (by decide +kernel)

private theorem row654526 : Complete 654526 :=
  complete_of_check 654526 22
    0xffff08afeffd172f3ff336b8ffb6de63fee2e88ffb8d621fe81c885fa03a207e7d688778e9e215e39988178c8a215639288158c6e204627a80118a06204553c8011550e2041820c0105ab72001618c0005473 (by decide +kernel)

private theorem row916670 : Complete 916670 :=
  complete_of_check 916670 29
    0x3fffafe77fff109beffc8137bff4b79affbfd62bfeffc98ffbcc623fef388a7fa75621fe8f58a5fa71e217e8e7881fa28629de4ae08779328295e5020857946a205e4cd8a5594e821565138815931a2046464801191ae2045638801158fe20418d5001062522001611c0005457 (by decide +kernel)

private theorem row1047742 : Complete 1047742 :=
  complete_of_check 1047742 29
    0x3fff99b37fff1108fffc45e2fff01f8affc06223fef548b7fa86e29fe9ff887fa47e297e9f1885fa446207e8af8b7787e429de30308778c7c295e38108578e58205e3a40a558fc421563ff08159018204640d0011905020455ef001157f4204173d40105cd9200160ac000543b (by decide +kernel)

public theorem class190 : ∀ b ∈ extensions 10 10 190, Complete b := by
  have known : extensions 10 10 190 = [190,524478,16574,540862,18622,542910,19646,543934,552126,617662,879806,556222,621758,883902,654526,916670,1047742] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row190
  · exact row524478
  · exact row16574
  · exact row540862
  · exact row18622
  · exact row542910
  · exact row19646
  · exact row543934
  · exact row552126
  · exact row617662
  · exact row879806
  · exact row556222
  · exact row621758
  · exact row883902
  · exact row654526
  · exact row916670
  · exact row1047742

private theorem row254 : Complete 254 :=
  complete_of_check 254 18
    0xfffee533effb968f3fee683edfb984f37ee6f3c9fb9d8d27ee7d349bba10d266e8b34993a48d260b767488168dd240e9934803a80d000ea7300037b28000a2ec00005ae (by decide +kernel)

private theorem row16638 : Complete 16638 :=
  complete_of_check 16638 19
    0x3fffc47afbff3623cffcdc0fb7f3693cdfcddcf27f37e349fce14d26f38c3499ce4cd26539a34984691d241118b090403fc040d05a01027a3004045fb00035d68000a12c00009d6 (by decide +kernel)

private theorem row18686 : Complete 18686 :=
  complete_of_check 18686 28
    0xffff125beffd1e8f3ff48838ffc302fb7f4813cdfd23ce37f0abbc9fd258d27f2b6f89fc23ec27ecf1f49bcc0fc26ed61f499cd5fc266dd8f4994d43c264dd1f0913923c044bd1a01120bf00443c1f0903d2fc040c41a0102423004047bb00032028000932c0000a46 (by decide +kernel)

private theorem row19710 : Complete 19710 :=
  complete_of_check 19710 31
    0x3fffc4b2fbff3c9bcffca3ae3fecc9bedfceb6f37f272b8dfb2b6f27f209b49fc842e27ebfeb09fb016e07e671b01f99e2d26f1b5b09bae1ec06e5b4b499c6bac266b80b01996b6c046020a011809e0046090b01118da804462f80110f23c0406e5a0101b7a0040489b0001d8e800075c80000a9a (by decide +kernel)

private theorem row23806 : Complete 23806 :=
  complete_of_check 23806 28
    0xffff133beffcf42f3ff295b8ffb342fb7f3b4bcdfc9e6e37ecb4bc9fc85ed27f21eb89fb032c27ec13b81f99fec07e686a01f9a36d26f1bcb09bae3ac06e5bba01b970a804e0358013827a804602e8011825e804462880110d0f80406d780101242800075580000ab6 (by decide +kernel)

private theorem row31998 : Complete 31998 :=
  complete_of_check 31998 21
    0x3fffc4eafbff41dbcffcbc2e3fed4ebedfd006f37f2d4b8dfb4caf27f256b49fc7afe27ec6eb09faef7e07e720b01f9c9e807e5f1c01f81af005e0cdc01385c2004616280110ac3004049780000ad2 (by decide +kernel)

private theorem row556286 : Complete 556286 :=
  complete_of_check 556286 20
    0xffff0d0feffd05af3ff2e9b8ffb51efb7f3fabcdfcb36e37ed2bbc9fc93ee27ec67b81f9c66607e79e881f9e96007e5f9c817880e005e20a801385a6004615b8011542e00416648000541f (by decide +kernel)

private theorem row621822 : Complete 621822 :=
  complete_of_check 621822 22
    0xffff098feffd156f3ff32fb8ffb6c263fee27bedfd102f37f31ab8dfb66e637ee12985fa002217e807981f9f22207e7cf801f9803215e38b88178c36005e314801389ce004626c801154d60041659c0005403 (by decide +kernel)

private theorem row883966 : Complete 883966 :=
  complete_of_check 883966 26
    0xfffec9adfffc513fbff25fdeffc4176bfefee98ffbcaafb7f3a1dedfc3fb6b7efd998dfbc56697e9b98a5fa702617e8d9885fa382607e893881fa26a007e6afca57959e215e50c881792e2005e4bf801391760046456801158c60041840800053e7 (by decide +kernel)

private theorem row654590 : Complete 654590 :=
  complete_of_check 654590 19
    0x3fffc1f3fbff463bcffccf6e3fedbe98ffb8f223febc5c87fa08e217e815881f9f76007e607c8778eba215e3a088178ca6005e33080138a3e00462888011552a0041652c00053cb (by decide +kernel)

private theorem row916734 : Complete 916734 :=
  complete_of_check 916734 25
    0x3fffafaf7fff14bfeffc7db7bff10cdaffc00e2bfecf9d8ffbcfe23fec35ca7fa77221fe8fc8a5fa73a217e8ee881fa2a2007e6b6ca7792d421de4d10a579424215e52188179352005e4db801391e600464728011591a004189b800053af (by decide +kernel)

private theorem row1047806 : Complete 1047806 :=
  complete_of_check 1047806 25
    0x3fff997b7fff14f8fffba5b2ffede0caffb5a723fec74cb7fa88a29fea06887fa49a297e9f8885fa462207e8b6801f9cd32dde2000a778c2821de3260a578e20215e39d08178eac005e3b200138f00004641b00115810004172f40005393 (by decide +kernel)

public theorem class254 : ∀ b ∈ extensions 10 10 254, Complete b := by
  have known : extensions 10 10 254 = [254,16638,18686,19710,23806,31998,556286,621822,883966,654590,916734,1047806] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row254
  · exact row16638
  · exact row18686
  · exact row19710
  · exact row23806
  · exact row31998
  · exact row556286
  · exact row621822
  · exact row883966
  · exact row654590
  · exact row916734
  · exact row1047806

private theorem row510 : Complete 510 :=
  complete_of_check 510 18
    0xffff15c3effc58cf3ff16a34ffc5c4d2ff178349fc5fcd2ef186349bc634d267194349941c1d260b6f74881671d241150b480466cd000e9bb00037968000a27c0000832 (by decide +kernel)

private theorem row16894 : Complete 16894 :=
  complete_of_check 16894 19
    0x3fffc576fbff4c73cffd338d3ff3d5f4bfcf73d27f3e3f4bbd08bd26f429f499d1bfd265468f4984675d241111b0904023c040cfea010278700404c1b00035ba8000a0bc0000c5a (by decide +kernel)

private theorem row18942 : Complete 18942 :=
  complete_of_check 18942 29
    0x3fffc592fbff4c8bcffd2fad3ff29af8ffc31ec3fecd5f4bfcaa3c2fece3f49fcabfc27eceaf4bbcbd7c2eed53f49bcbf3c26ed5af499cd27c266dcaf4994d0bc264dc3f0913907c044bcaa01120a300443b3f0903d13c040c3aa010240700404ddb00031e6800092bc0000cca (by decide +kernel)

private theorem row19966 : Complete 19966 :=
  complete_of_check 19966 31
    0x3fffc5aefbff3d7bcffca72d3ff2a3b8ffb35ec3fecdeb4bfc8cec2fec28b49fc896c27ec1ab01f9a52d2ef1d8b0bbaeaad26f1cab09bae72c06e5d0b499c70ec266b95b0199726c04603ca011810e00460a5b0111886804461a80110eebc0406d0a0101b2600404e4b0001d3a800074780000ce6 (by decide +kernel)

private theorem row24062 : Complete 24062 :=
  complete_of_check 24062 28
    0xffff172beffcf7af3ff2aab4ffc8c7e3fece5b0ffb09bd2ff23ab0bfb0bed27f22cb09fb086c07e69ba01f9a8ad2ef1dfb0bbaec6d26f1d1b09bae8ec06e5d7a01b977a804e051801382ce804604a801182b2804461380110cf380406c2801013ae800074080000d02 (by decide +kernel)

private theorem row56830 : Complete 56830 :=
  complete_of_check 56830 29
    0x3fffc5e6fbff3e5bcffcac6d3ff223f8ffb3b2c3fec18e0ff9a4bd2ff22af0bfb07f82fe699e03f9a83807e6a9b4bbc79ac2eebb8a0bb9cb380ee5eca01b979680ce06680338322804e05f801383068046058801182ea804460c80110cd780406bb80101383800073980000efa (by decide +kernel)

private theorem row32254 : Complete 32254 :=
  complete_of_check 32254 19
    0x3fffc602fbff424bcffcbded3ff1d6f8ffb556c3feba8f4bfc777c2febaff49fc793c27ebb6f01f9cba807e5eac01f8193005e0c6c01385fa004617780110aa7004048cc0000d1e (by decide +kernel)

private theorem row65022 : Complete 65022 :=
  complete_of_check 65022 22
    0xffff187beffd0aef3ff2feb4ffc723e3fed5cb0ffae6b83fe5cef4bfc73fc2feba1e0bf975780fe5dcc03f813f807e5e3c01f817700de0b1c01782ff00ce17cc0138632004618580110a8b0040485c0000f32 (by decide +kernel)

private theorem row130558 : Complete 130558 :=
  complete_of_check 130558 20
    0xffff18ebeffd1c6f3ff34bb4ffc707e3fedccb0ffae4f83fe5c7c0ff80eb01fe041c03f8123007e056c077828f00de0aac01782e300ce175c013860f004629d80110a53004047ec000109e (by decide +kernel)

private theorem row654846 : Complete 654846 :=
  complete_of_check 654846 21
    0x3fffc1d7fbff46abcffcd12e3fedc598ffb90e23febccc0ff988f21fe82a807f987300fe615c01f983b21de3b580778ef200de33e80178cde00ce2ab80138a92004629680115546004164bc0005377 (by decide +kernel)

private theorem row916990 : Complete 916990 :=
  complete_of_check 916990 25
    0x3fffadd37fff152feffc68b7bff113daffc02a2bfed00d8ffbd1a23fec3cc0ff9b4b29fe9e3887fa40e01fe6cbc03f9b13007e6bdca7792f021de4d80077937c00de4e98017938a00ce48e8013921e00464808011593600418e18000535b (by decide +kernel)

private theorem row1048062 : Complete 1048062 :=
  complete_of_check 1048062 25
    0x3fff96877fff198cfffba772ffede7caffb5c323fec7bc0ff9d432dfea298a7fa83621fe92d807f9d2700fe742c01f9cef2dde2070a778c4421de32d00778cd000de33b00178ee400ce34200138f1c00464220011538d00414dc40005355 (by decide +kernel)

public theorem class510 : ∀ b ∈ extensions 10 10 510, Complete b := by
  have known : extensions 10 10 510 = [510,16894,18942,19966,24062,56830,32254,65022,130558,654846,916990,1048062] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row510
  · exact row16894
  · exact row18942
  · exact row19966
  · exact row24062
  · exact row56830
  · exact row32254
  · exact row65022
  · exact row130558
  · exact row654846
  · exact row916990
  · exact row1048062

private theorem row1022 : Complete 1022 :=
  complete_of_check 1022 20
    0xfffeb1ff7ffaadbd7fea38f4ffa67bd6fe93cf4bfa2fbd27e878f5bba0e7d2ee7e5f49b9eb7d266783f4991c17d260656f4881667d24065df4801683d0005a7f00016bb80005cac00017ef (by decide +kernel)

private theorem row17406 : Complete 17406 :=
  complete_of_check 17406 21
    0x3fffac9bdffeabdf5ffa8ffd3fe9a5f5bfa50fd2fe8c5f49fa1ffd6ee840f4bb9fb3d26e7b4f4999e2bd26470cf4981993d24066bf09019cbc040679e0101a5700406b1f00016d780005d1c000180b (by decide +kernel)

private theorem row19454 : Complete 19454 :=
  complete_of_check 19454 30
    0xfffeb2df7ffab13d7fea46f4ffa6b3c3fe9baf5bfa52bd2fe8ccf0bfa36bd27e886f09fa253d6ee847f4bb9fcfc2ee801f49b9eefc26e7c9f4999e47c26679ff4991c4fc26471af0911c87c044728e0111cbf0044736f0901a03c040687e0101a7300406b8f00016f380005d8c0001827 (by decide +kernel)

private theorem row20478 : Complete 20478 :=
  complete_of_check 20478 32
    0xfffeb34f7ffab2fd7fea4df4ffa6cfc3fe9c1f5bfa547d2fe8d3f0bfa387d27e88df09fa26fc07e6b0b5bba13bd2ee7faf0bba023d26e7c2f09b9f43c06e601b4999e63c2667a6f01997eac04606aa011818e00460d6b01117c280445e980111cf7c04068ee0101a8f00406bff000170f80005dfc0001843 (by decide +kernel)

private theorem row24574 : Complete 24574 :=
  complete_of_check 24574 29
    0x3fffacefdffead2f5ffa953d3fe9c8f0ffa73fd6fe958f4bfa3a3c2fe8eff49fa28bc27e8a9f01f9ade807e6beb5bba157d2ee80ff0bba05bd26e7d7f09b9f7bc06e608a01b983e804e05580138392804605c8011837680445e280111d1380406aac0101b1b80005e6c000185f (by decide +kernel)

private theorem row57342 : Complete 57342 :=
  complete_of_check 57342 30
    0xfffeb42f7ffab67d7fea5bf4ffa75bc3fe9dde0ffa793d6fe95ff4bfa3dbc2fe8fde0bfa41380fe6cca01f9b16d6ee85cf4bba077c2ee824e0bba0af80ee61da01b985a80ce040803383e6804e047801383ca804604e801183ae80445db80111d2f804069f80101b3780005edc000187b (by decide +kernel)

private theorem row188414 : Complete 188414 :=
  complete_of_check 188414 35
    0x3fffad27dffeae0e7ffab9fd7fea62e5ffa9a787fea70e0ffa7afd6fe966e5bfa5b786fe974e0bfa42f84fe6efa03f9b86807e6dab5bba18f96ee86ae1bba1c782ee832e13b990280ee632a01b98ae84ce0168133848e80ce02480338456804e02b8013843a80460328011841e80445bf80111d4b804068a80101b5380005f4c0001897 (by decide +kernel)

private theorem row32766 : Complete 32766 :=
  complete_of_check 32766 19
    0x3fffad43dffeaeef5ffa9dfd3fe9f2f0ffa7e7d6fe97bf4bfa44bc2fe919f49fa2c3c27e8b7f01f9cd6807e73c801f8357005e2118013866a004619380111d6700406dbc00018b3 (by decide +kernel)

private theorem row65534 : Complete 65534 :=
  complete_of_check 65534 22
    0xfffeb57f7ffabd7d7fea7ef4ffa803c3fea07e0ffa83bd6fe982f4bfa483c2fe927e0bfa4bb80fe74a803f83ab807e743801f837300de21f8017886200ce1af801386a200461a180111d8300406e2c00018cf (by decide +kernel)

private theorem row196606 : Complete 196606 :=
  complete_of_check 196606 27
    0x3fffad7bdffeafce7ffac0fd7fea85e5ffaa3387fea93e0ffa857d6fe989e5bfa64386fe997e0bfa4d784fe76d813f8ae380fe75f803f8683807e758801f864b04de242803788d2005e22d8133876600ce1cb8013871200461bd80111d9f00406e9c00018eb (by decide +kernel)

private theorem row131070 : Complete 131070 :=
  complete_of_check 131070 19
    0x3fffad97dffeb0af5ffaa6bd3fea1cf0ffa88f83fea2ac0ff83ff01fe0f8c03f83c7007e0e3c0778f4600de35380178d3200ce2c780138b0200462b980111dbb00406f0c0001907 (by decide +kernel)

private theorem row262142 : Complete 262142 :=
  complete_of_check 262142 26
    0xfffeb6cf7ffac479ffeb18f5ffaa8797feaa8e1ffaabf07fe2cde0ffa8c703fe1b5c17f8b1b01fe1aec13f8aff00fe1a7c01f866705de22a00778d7804de23100378da2005e361813388e000ce2e380138b7200462d580111dd700406f7c0001923 (by decide +kernel)

private theorem row524286 : Complete 524286 :=
  complete_of_check 524286 26
    0xfffe64d37ff9bf09ffe77a07ff90af0ffe3d7c1ff8d6703fe225c37f8f4305fe352c07f887b04fe34bc03f885f007e210c377883805de21500778d2404de21c00378d40005e3ce0133888c00ce35700138f54004642900111df300406fec000193f (by decide +kernel)

private theorem row1048574 : Complete 1048574 :=
  complete_of_check 1048574 29
    0x3fff80377ffe1334fff84b11ffe1254bff84790ffe11741ff844103fe1094b7f84090dfe0fb417f83d101fe0ed413f839900fe0df401f83612dde0d14377832905de0c3407782f104de0b5403782b9005e0a74133828100ce09940138249004608b40110211004007d400001d9 (by decide +kernel)

public theorem class1022 : ∀ b ∈ extensions 10 10 1022, Complete b := by
  have known : extensions 10 10 1022 = [1022,17406,19454,20478,24574,57342,188414,32766,65534,196606,131070,262142,524286,1048574] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1022
  · exact row17406
  · exact row19454
  · exact row20478
  · exact row24574
  · exact row57342
  · exact row188414
  · exact row32766
  · exact row65534
  · exact row196606
  · exact row131070
  · exact row262142
  · exact row524286
  · exact row1048574

private theorem row1 : Complete 1 :=
  complete_of_check 1 29
    0x3fff81d8ffbe07d3fee8210ffb808b3fec0248ff300993ecc0280ffa00a73fc802b8fb200b53f8802f0fa200c33c880328d2200d13fe00360ff000df3ec00398fe000ed3e8003d0f2000fb34800408fc001093e000440f00011734000478e000125300004b0800013300000036 (by decide +kernel)

private theorem row524289 : Complete 524289 :=
  complete_of_check 524289 26
    0xfffe64fbfef9bfaffba77cbfee10a5ffb03d57fcc0d5dfb302237fe80f39ff203507ec80871fe203497e880855f22020e7fe00842ff00217bec00d2efe0021ebe800d4af2003d0bf000896f800359bc000f5ee00042b98001de920006fc40001935 (by decide +kernel)

private theorem row786433 : Complete 786433 :=
  complete_of_check 786433 26
    0xfffe648bfef9bdeffba775bfee0b57ffb02dcffcc0b8ffb302387fe80d87ff20368fec808c5fe2035e7e8808a9ff80199bfc0069efb002bfbf8006bafa002c6bf0006d67c00a31be000b367800aaf9a002aa22800aa198002c622000b1180002db2 (by decide +kernel)

private theorem row917505 : Complete 917505 :=
  complete_of_check 917505 19
    0x3fff9906ffbe6f0bfee9dbaffb82b9ffec0b03ff302c7ffe80d33ff20353ff880f47ff800e3bfc003c6fe000f8bf0003fe7c00a2a8f00288e2c00a1c8a002a6a2000b0a80002d96 (by decide +kernel)

private theorem row851969 : Complete 851969 :=
  complete_of_check 851969 27
    0x3fff98eaffbe6e9bfee9d9effb81bdffec0713ff301cbfecc0767ffa022dffc808d3fb20242ffe0064a7f80758ffc006827f0075ffec00ae27b0076ddf4024d679009979a40264229009899f0028567800a939a002a322800a8598002c0e2000afc80002d7a (by decide +kernel)

private theorem row983041 : Complete 983041 :=
  complete_of_check 983041 22
    0xfffe633bfef9b8affba760bfee0687ffb01a8ffcc06bfffa0218ffc8087fff800dc9fe01d0fff000ea9fc01d2b7d0092e8f40249e2d009208a40260a7c00a0e8f00281e2c00a008a0029fa2000af580002d5e (by decide +kernel)

private theorem row1015809 : Complete 1015809 :=
  complete_of_check 1015809 19
    0x3fff98b2ffbe6dbbfee9d66ffb8193ffec066bffa0211ffe003567f8073ccfe01cd73d808b78b6022c23d009198b40244a290097b8f0027e62c009f28a0029de2000aee80002d42 (by decide +kernel)

private theorem row860161 : Complete 860161 :=
  complete_of_check 860161 35
    0x3fff98967ffe5f4bfef9b527fbe68affee9d4a7fba5bfffee041f7fb8032ffec043b7fb002bffcc04577f30024fecc048f7b30016dfe418af7f10632dec419037d108329e4421c6691086a8a44218e7f806dadfc01b877b006efdf40242e79009749a4025b629009669f0027ae7800a709a0029a62800a6298002b9e2000ae080002d26 (by decide +kernel)

private theorem row991233 : Complete 991233 :=
  complete_of_check 991233 30
    0xfffe61e9fff97b6ffbe6cd9fef9a7fffba74b9fee976fffb80ebdfee013bffb00f2dfec011fff300f9dfcc01037f90616dfc418777d1082b8f4420922d1081d8a4421727f806c5dfc01b337d009048f4023f62d008f68a40257e7c009e48f0027762c009d68a00296e2000ad980002d0a (by decide +kernel)

private theorem row1024001 : Complete 1024001 :=
  complete_of_check 1024001 29
    0x3fff985e7ffe5e6bfef9b1a7fbe6aabfee9d127fba5e2ffee03777fb805cffec03937fb0055dfe4183f3f90608cf641f7a2d907d78f44205a2d1080f8a4421567f806becfe01adf3d808a98b60228a3d008ef8b4023a229009588f00273e2c009c88a0029522000ad280002cee (by decide +kernel)

private theorem row1028097 : Complete 1028097 :=
  complete_of_check 1028097 32
    0xfffe6109fff977e3ffe5c3bfef9afe7fbe6a38fef9a3affba73d9fee97a73fba5f0ffee035b7fb8063cfee01ab3f985facf661e9a2d987988fe418073d907d08b641f0a3d108088b441fea291084e8fe01ac33d8089b8b6022363d008e18b40234e29009518f0027062c009b38a0029362000acb80002cd2 (by decide +kernel)

private theorem row1029121 : Complete 1029121 :=
  complete_of_check 1029121 30
    0xfffe6099fff97623ffe5bcbfef9ae27fbe69c8fef9a1e3dbe680bfee9cda7fba72f8fee9ca23dba7218f669c6a2d9a7138f661e7e2d987918f641f262d907bb8f4420062d107f38a44211e3d808948b60221a3d008da8b402332290094a8f0026ea2c009ac8a00291a2000ac480002cb6 (by decide +kernel)

private theorem row1031169 : Complete 1031169 :=
  complete_of_check 1031169 21
    0x3fff980a7ffe5d18fff96d6ffbe6b19fef9a563fbe6798f6f99ca2dbe66b8b6799922d9a70c8b661e2a2d907b48b441fb229108408b6021fe2d008c58a40250e2c009a58a0028fe2000abd80002c9a (by decide +kernel)

private theorem row1047553 : Complete 1047553 :=
  complete_of_check 1047553 20
    0xfffe5fb9fff972a3ffe5ae8bff969e2dfe5a08b6f99762dde5998b67995a2d9a7058b661e0e2d907ad8b441f9629108398b6021e22d008be8a4024f22c0099e8a0028e22000ab680002c7e (by decide +kernel)

public theorem class1 : ∀ b ∈ extensions 10 10 1, Complete b := by
  have known : extensions 10 10 1 = [1,524289,786433,917505,851969,983041,1015809,860161,991233,1024001,1028097,1029121,1031169,1047553] := by decide +kernel
  intro b hb
  rw [known] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1
  · exact row524289
  · exact row786433
  · exact row917505
  · exact row851969
  · exact row983041
  · exact row1015809
  · exact row860161
  · exact row991233
  · exact row1024001
  · exact row1028097
  · exact row1029121
  · exact row1031169
  · exact row1047553

end LeapsInBounds.Proofs.AffineGeneralSeven
