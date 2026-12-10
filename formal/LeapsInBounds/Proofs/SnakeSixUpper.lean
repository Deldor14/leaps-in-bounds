module

public import LeapsInBounds.Statements.SnakeInTheBox
import LeapsInBounds.Proofs.SnakeSixSearch
import Mathlib.Tactic.IntervalCases

/-!
Exact kernel-verified upper bound `SnakeInTheBox.UpperBound 6 26` for the
6-dimensional snake-in-the-box problem, via exhaustive bitmask search
certificates checked by `SnakeSixSearch.checkFlat`.
-/

namespace LeapsInBounds.Proofs.SnakeSixUpper

open SnakeInTheBox LeapsInBounds.Proofs.SnakeSixSearch

private theorem chunk_0 :
    checkFlat 20 13 true 0x50cb50cbffff 18 16 4 [
      0x1c32dc32ffffe10,0x8001c32fcbaffffe0c,0x28001c32febaffffdcc,0x2a001c32ffbaffffdca,0x2b001c32fffbffffd6a,0x2b401c32fffbffffd69,0x2fc05c72fffbffffce9,0x2fc0dcf2fffbffffce7,0x2fcadcf2fffbffffca7,0x2febdcf2fffbffffca5,2,0x2ffbdcf2fffbffffc85,
      2,2,0x2fc0def2fffbffffcc7,0x2fc0fff2fffbffffcc5,0x2fc0fff3fffbffffca5,0x2fc1fff3fffbffffca4,0x2fd3fff3fffbffffc64,0x2ff3fff3fffbffffc63,0x2ffbfff3fffbffffc43,2,2,0,
      0x3fc45c72fffbffffce7,0x3fd45c72fffbffffcc7,0x3ff55c72fffbffffcc5,0x3fff5c72fffbffffc85,2,2,0x3ff75c73fffbffffc85,0x3ff7dc73fffbffffc84,0x3fffdc73fffbffffc64,0x3fffdc7bfffbffffc63,2,0x3ff75d73fffbffffc84,
      0x3ff75f73fffbffffc64,2,2,0x2fc5dc72fffbffffce6,0x2fcfdc72fffbffffca6,0x2fefdc72fffbffffca5,0x2fffdc72fffbffffc85,2,2,2,2,0x2fc05df2fffbffffce7,
      0x2fc05ff2fffbffffcc7,2,0x2fc05ff3fffbffffca7,2,0x2fc15ff3fffbffffca6,2,0x2b011c32fffbffffd69,0x2b135c33fffbffffce9,0x2b33dc33fffbffffce7,0x2bbbdc33fffbffffca7,0x2bbfdc3bfffbffffca5,2,
      2,0x2bfbdcb3fffbffffca5,2,2,0x2b3bdc33fffbffffcc7,0x2b3fdc3bfffbffffcc5,2,2,0x2b57dc33fffbffffce6,0x2bdfdc33fffbffffca6,2,0x2bdfdcb3fffbffffca5,
      2,2,2,0x3b375c33fffbffffce6,0x3b3f5c33fffbffffcc6,2,2,0x3f375c33fffbffffcc6,0x3f775c33fffbffffcc5,0x3ff75c73fffbffffc85,2,2,
      0x2b135d33fffbffffce8,0x2b135f73fffbffffca8,0x2b137ff3fffbffffca6,0x2b937ff3fffbffffc86,0x2bd3fff3fffbffffc84,0x2fd3fff3fffbffffc64,2,0x2bdbfff3fffbffffc64,2,0,0x2b535ff3fffbffffca6,0x2bd35ff3fffbffffc86,
      0x2bd3dff3fffbffffc85,0x2bdbdff3fffbffffc65,2,2,2,0x2b821e32ffbaffffd4a,2,0x2bc29eb2ffbaffffd47,0x2fc2def2fffaffffcc7,2,2,0x2fc2dff2fffaffffcc6,
      0x2fc2dff3fffaffffca6,0x2fc3dff3fffaffffca5,2,0,0x2bcadeb2ffbaffffd07,2,2,0x2bc29ef2ffbaffffd27,0x2bc29ff2ffbaffffd26,0x2bc29ff3ffbaffffd06,0x2bc39ff3ffbaffffd05,0x2bd3dff3ffbbffffca5,
      0x2bd7dff3ffbbffffca4,2,2,0,0x2ba39e32ffbaffffd47,0x2bb3de33ffbbffffcc7,2,2,0x2bb3df33ffbbffffcc6,0x2bb3df73ffbbffffca6,2,0,
      0x2babde32ffbaffffd07,2,2,0x2bbb9e32ffbaffffd07,2,2,0x2b823fb2ffbaffffd47,0x2b823ff3ffbaffffd07,0x2bc23ff3ffbaffffd06,0x2fc27ff3fffaffffca6,2,2,
      0,0x2b833ff3ffbaffffd06,0x2b937ff3ffbbffffca6,2,2,0,0x2b823ff2ffbaffffd27,0x2bc23ff2ffbaffffd26,0x2fc27ff2fffaffffcc6,2,2,0,
      0,0x3a203c32febaffffdc8,0x3f303c32febaffffd68,2,2,2,0x3ba23e32febaffffd48,2,2,2,2,0x3a3a3c32febaffffd68,
      2,2,2,0x3a203e32febaffffda8,2,0x8801c32fefaffffdac,0x8c01c32fffaffffdaa,0x9c01c32fffbffffd6a,0x9c11c32fffbffffd69,0x9d35c33fffbffffce9,0xbf3dc33fffbffffce6,0xbfbdc33fffbffffcc6,
      2,0x2bfbdc33fffbffffca6,2,2,0x2bf3de33fffbffffca6,2,2,0x9d7dc33fffbffffce7,0x9dfdc33fffbffffcc7,0x9ffdc3bfffbffffcc5,0x29ffdc3bfffbffffca5,2,
      2,2,0x19f75c33fffbffffce6,0x39ff5c33fffbffffca6,2,2,2,0x3df75c33fffbffffca6,2,0,0x9d35d33fffbffffce8,0x9d35f73fffbffffca8,
      0xbd37ff3fffbffffca5,0,0x2bd37ff3fffbffffc85,2,0x2bd37ff3fffbffffc85,2,2,2,0xdc05c72fffaffffd2a,2,0x1dc45c72fffaffffd28,0x3dd45c72fffaffffce8,
      2,0x3df55c72fffaffffce6,0x3dff5c72fffaffffca6,2,2,2,2,0xdc5dc72fffaffffd27,0xdcfdc72fffaffffce7,2,2,2,
      2,0xdc05df2fffaffffd28,0xdc05ff2fffaffffd08,0xfc07ff2fffaffffd06,0x2fc07ff2fffaffffce6,2,0x2fc27ff2fffaffffcc6,2,2,0xdc05ff3fffaffffce8,0xfc07ff3fffaffffce6,0x2fc07ff3fffaffffcc6,
      2,0x2fc27ff3fffaffffca6,2,2,0xdc15ff3fffaffffce7,2,0xa801c32fffaffffdaa,0xb801c32fffbffffd6a,0xb811c32fffbffffd69,0xb935c33fffbffffce9,0xbb3dc33fffbffffce7,0xbbbdc33fffbffffcc7,
      0xbbfdc3bfffbffffcc5,2,2,0x2bbbdc33fffbffffca7,0x2bbfdc3bfffbffffca5,2,2,0x3bbbfc33fffbffffca5,0x3fbbfc33fffbffffc85,2,0x3bbbfe33fffbffffc85,2,
      0xbd7dc33fffbffffce6,0xbdfdc33fffbffffcc6,2,2,0xfd7dc73fffbffffca6,0x1fd7dc73fffbffffca5,0x3fd7dc73fffbffffc85,2,2,0x1bb75c33fffbffffce6,0x3bbf5c33fffbffffca6,2,
      0x3bbf7c33fffbffffca5,0x3bbf7e33fffbffffc85,2,2,0x3fb75c33fffbffffca6,0x3fb77c33fffbffffca5,0x3fb77e33fffbffffc85,2,0x3ff75c33fffbffffca5,0x3ff75c73fffbffffc85,2,0xb935d33fffbffffce8,
      0xb935f73fffbffffca8,0xb937ff3fffbffffca6,0,0x2b937ff3fffbffffc86,0x3bb37ff3fffbffffc84,0x3fb37ff3fffbffffc64,2,0x3bbb7ff3fffbffffc64,2,0xbd35ff3fffbffffca6,0,0xfd35ff3fffbffffc86,
      0x1fd75ff3fffbffffc84,0x3fd75ff3fffbffffc64,2,2,2,0x2b821e32fffaffffd2a,2,0x3ba23e32fffaffffd27,0x3fb23e32fffaffffce7,2,2,0x3bba3e32fffaffffce7,
      2,2,0,0x2ba39e32fffaffffd27,2,0x2babde32fffaffffce7,2,2,0x2bbb9e32fffaffffce7,2,2,0x2b823fb2fffaffffd27,
      0x2b823ff3fffaffffce7,0x2bc23ff3fffaffffce6,0x2fc27ff3fffaffffca6,2,2,0x2b833ff3fffaffffce6,2,0x2b823ff2fffaffffd07,0x2bc23ff2fffaffffd06,0x2fc27ff2fffaffffcc6,2,2,
      0,0xac09cb2fefaffffda8,0xfc0dcf2fefaffffd28,2,2,2,0xfc0ddf2fefaffffd27,0xfc0dff3fefaffffce7,0xfc0fff3fefaffffce6,0x2fc0fff3fefaffffcc6,2,0xfc1dff3fefaffffce6,
      2,0x2bc29eb2fefaffffd28,2,2,2,2,0xacadcb2fefaffffd48,2,2,2,0xac09ef2fefaffffd68,0xac09ff2fefaffffd67,
      0xbc09ff3fefaffffd27,0xbc19ff3fefaffffd26,0xbd3dff3fefbffffca6,0xbf3dff3fefbffffca5,2,0xbd7dff3fefbffffca5,2,2,2,2,2,0x8081c32fcbeffffdcc,
      0x80c1c32fcbeffffdcb,0xc1c5c36fcbeffffd4b,0x1c3d5c36fcbeffffd48,0x3c3f5c36fcbeffffd08,0x3e3fdc36fcbeffffd06,0x3ebfdc36fcbeffffce6,2,2,0x3e3f7c36fcbeffffd06,2,0x3e3f7e36fcbeffffce6,2,
      0x1d3f5c37fcbfffffcc8,0x1f3fdc37fcbfffffcc6,0x1fbfdc37fcbfffffca6,2,2,2,0x1d3f5d37fcbfffffcc7,2,0x1d3f5c37fdbfffffcc7,2,0x3d3d5c36fcbeffffd08,0x3f3d7c36fcbeffffd06,
      2,0x3f3d7e36fcbeffffce6,2,2,0xc5ddc36fcbeffffd48,0xcdfdc36fcbeffffd08,0xeffdc36fcbeffffd06,0x2effdc36fcbeffffce6,2,2,0xedfdcb6fcbeffffd06,2,
      0xedfdef6fcbeffffcc6,0xedfdff6fcbeffffcc5,0xfdfdff7fcbeffffc85,0,2,2,0xd5fdc37fcbfffffcc8,0xf7fdc37fcbfffffcc6,0x2f7fdc37fcbfffffca6,2,2,2,
      0xd5fdd37fcbfffffcc7,2,0xd5fdc37fdbfffffcc7,2,0xddddc76fcfeffffcc8,0xfdddcf6fcfeffffcc6,2,0xfdddef6fcfeffffca6,2,2,0xdddddf6fcfeffffcc6,0xddddff6fcfeffffca6,
      2,2,0xddddc76fdfeffffcc7,2,0x1c5c5c36fcbeffffd49,0x3d5c5c36fcbeffffd09,0x3f7c7c36fcbeffffd06,2,0x3f7e7c36fcbeffffce6,2,0x3f7c7e36fcbeffffce6,2,
      2,0x1ddc5c76fcfeffffcc9,0x1fdcdcf6fcfeffffcc6,2,0x1fdedcf6fcfeffffca6,2,0x1fdcdef6fcfeffffca6,2,2,0x1ddc5df6fcfeffffcc7,0x1ddc5ff6fcfeffffca7,0x1fdc7ff6fcfeffffca5,
      0x3fdc7ff6fcfeffffc85,0x3ffc7ff6fcfeffffc84,0x3ffe7ff6fcfeffffc64,2,2,2,0x1ddc5c76fdfeffffcc8,2,2,0x82c9c3afcbeffffdc8,0xc3cdc3efcbeffffd48,2,
      2,2,0,0x283e9c3afcbeffffd68,2,2,2,0x8aedc3afcbeffffd68,2,2,2,2,
      0x2c881c32fcbaffffd8c,0x3ccc1c32fcbaffffd89,0x3ddc1c32fcbaffffd49,2,0x3dfd1c32fcbaffffd47,0x3dff1c32fcbaffffd27,2,0x3dff5c33fcbbffffcc7,2,2,0x3dff5d33fcbbffffcc6,2,
      0x3dff5c33fdbbffffcc6,2,0x3dcc5c72fcfaffffd09,2,0x3dcddc72fcfaffffd07,0x3dcfdc72fcfaffffce7,2,2,0x3dcc5df2fcfaffffd07,0x3dcc5ff2fcfaffffce7,2,0x3dcc5ff3fcfaffffcc7,
      2,0x3dcd5ff3fcfaffffcc6,2,0x3dcc5c72fdfaffffd08,0x3dcc5c72fffbffffcc8,0x3fcc5c72fffbffffcc7,2,0x3dcd5c72fffbffffcc7,2,0x3cdc5c36fcbeffffd09,0x3cfd5c36fcbeffffd07,0x3cff5c36fcbeffffce7,
      2,2,0x3cdddc36fcbeffffd07,0x3cdfdc36fcbeffffce7,2,2,2,0,0x3ea83c32fcbaffffd88,0x3fb83c32fcbaffffd48,2,2,
      0x3faa3e32febaffffd08,2,2,2,0x3faa3e32ffbaffffd07,0x3faa3e32fffbffffcc7,0x3fea3e32fffbffffcc6,2,0x3fab3e32fffbffffcc6,2,0x3eba3c32fcbaffffd48,2,
      2,0x3ea83e32fcbaffffd68,2,0x2ec89cb2fcbaffffd88,0x2fc8dcf2fcfaffffd08,2,2,0x2fc8ddf2fcfaffffd07,0x2fc8dff3fcfaffffcc7,2,0x2fc9dff3fcfaffffcc6,2,
      0x2fc8dcf2fdfaffffd07,0x2fc8dcf2fffbffffcc7,0,0x2fc9dcf2fffbffffcc6,2,0x2fca9eb2febaffffd08,2,2,2,0x2fca9eb2ffbaffffd07,0x2fca9eb2fffbffffcc7,0,
      0x2fcb9eb2fffbffffcc6,2,0x2ecadcb2fcbaffffd48,2,2,0x2ec89ef2fcbaffffd48,0x2ec89ff2fcbaffffd47,0x2fc89ff3fcbaffffd07,0x2fc99ff3fcbaffffd06,2,2,2,
      0x2cac9c3afcbaffffd88,0x2cbcdc3efcbeffffd08,2,2,0,0,0x2cbe9c3afcbaffffd48,2,2,0x2caedc3afcbaffffd48,2,2,
      2
    ] = some [] := by decide +kernel

private theorem chunk_1 :
    checkFlat 20 28 true 0x50cb50cbffff 18 16 5 [
      0x4001432dc76ffffdd0,0xc001432fcfeffffdcc,0x2c001432fefeffffd8c,0x2e001432fffeffffd8a,0x2f001432ffffffffd4a,0x2f011432ffffffffd49,0x2f135433ffffffffcc9,0x2f33d433ffffffffcc7,2,0x2f3bd433ffffffffca7,0x2f3fd43bffffffffca5,2,
      2,0x2f57d433ffffffffcc6,2,2,2,0x3f375433ffffffffcc6,0x3f3f5433ffffffffca6,2,2,0,0x2f135533ffffffffcc8,2,
      2,0x2f821632fffeffffd0a,2,0x2fc296b2fffeffffd07,0x2fc2d6f2fffeffffcc7,2,0x2fc2d7f2fffeffffcc6,0x2fc2d7f3fffeffffca6,0x2fc3d7f3fffeffffca5,2,0x2fcad6b2fffeffffcc7,2,
      2,0x2fc29ef2fffeffffcc7,0x2fc29ff2fffeffffcc6,0x2fc29ff3fffeffffca6,0x2fc39ff3fffeffffca5,2,2,0x2fa39632fffeffffd07,2,0x2fabd632fffeffffcc7,2,2,
      0x2fbb9632fffeffffcc7,2,2,0x2f8237b2fffeffffd07,0x2f8237f3fffeffffcc7,0x2fc237f3fffeffffcc6,0x2fc277f3fffeffffca6,2,0x2f8337f3fffeffffcc6,2,0x2f823ff2fffeffffcc7,0x2fc23ff2fffeffffcc6,
      0x2fc27ff2fffeffffca6,2,0x2f823ffafffeffffcc6,2,0x2f823fb2fffeffffce7,0x2f823fbafffeffffce6,0x2f8a3fbefffeffffca6,0x2f8e3fbefffeffffca5,2,2,0x3e203432fefeffffd88,0x3f303432fefeffffd48,
      2,2,0x3fa23632fefeffffd08,2,2,2,2,0x3e3a3432fefeffffd28,2,2,2,0x3e203e32fefeffffd48,
      2,2,0xc801432fefeffffd8c,0xe801432fffeffffd8a,0xf801432ffffffffd4a,0xf811432ffffffffd49,0xf935433ffffffffcc9,0xfb3d433ffffffffcc7,0xfbbd433ffffffffca7,0xfbfd43bffffffffca5,2,2,
      2,0xfd7d433ffffffffcc6,0xfdfd433ffffffffca6,2,2,0xfd7d473ffffffffca6,2,0x1fb75433ffffffffcc6,2,2,0x3fb75433ffffffffca6,0x3fb77433ffffffffca5,
      2,0xf935533ffffffffcc8,2,2,0x2f821632fffeffffd0a,2,0x3fa23632fffeffffd07,0x3fb23632fffeffffce7,2,0x3fba3632fffeffffcc7,2,2,
      0x3fa23e32fffeffffce7,2,0x2fa39632fffeffffd07,2,0x2fabd632fffeffffcc7,2,2,0x2fbb9632fffeffffcc7,2,2,0x2f8237b2fffeffffd07,0x2f8237f3fffeffffcc7,
      0x2fc237f3fffeffffcc6,0x2fc277f3fffeffffca6,2,0x2f8337f3fffeffffcc6,2,0x2f823ff2fffeffffcc7,0x2fc23ff2fffeffffcc6,0x2fc27ff2fffeffffca6,2,0x2f823ffafffeffffcc6,2,0x2f823fb2fffeffffce7,
      0x2f823fbafffeffffce6,0x2f8a3fbefffeffffca6,0x2f8e3fbefffeffffca5,2,2,0xec094b2fefeffffd88,0xfc0d4f2fefeffffd28,2,2,0xfc0d5f2fefeffffd27,0xfc0d7f3fefeffffce7,0xfc0f7f3fefeffffce6,
      0x2fc0fff3fefeffffca6,0x2fc0fffbfefeffffca5,2,2,0xfc1d7f3fefeffffce6,2,0x2fc296b2fefeffffd08,2,2,2,2,0xecad4b2fefeffffd28,
      2,2,2,0xec09ef2fefeffffd28,0xec09ff2fefeffffd27,0xfc09ff3fefeffffce7,0xfc19ff3fefeffffce6,2,2,2,2,0xc081432fcfeffffdac,
      0xc2c943afcfeffffda8,0xc3cd43efcfeffffd48,2,2,0,0x2c3e943afcfeffffd48,2,2,2,0xcaed43afcfeffffd48,2,2,
      2,0xc2c9c3efcfeffffd68,0,2,0x2c881c32fcfeffffd4c,0x3ea83c32fcfeffffd48,0x3fb83c32fcfeffffd08,2,2,2,0x3eba3c32fcfeffffd08,2,
      2,0x3ea83e32fcfeffffd28,2,0x2ec89cb2fcfeffffd48,0x2fc8dcf2fcfeffffce8,2,2,0x2fc8ddf2fcfeffffce7,2,2,0x2ecadcb2fcfeffffd08,2,
      2,0x2ec89ef2fcfeffffd08,0x2ec89ff2fcfeffffd07,0x2fc89ff3fcfeffffcc7,0x2fc99ff3fcfeffffcc6,2,2,2,0x2cac9c3afcfeffffd48,0x2cbcdc3efcfeffffce8,2,2,
      0,0x2cbe9c3afcfeffffd08,2,2,0x2caedc3afcfeffffd08,2,2,2,0x2c883cbafcfeffffd49,0x2c883ebafcfeffffd29,0x2e883fbafcfeffffd27,0x2f883ffbfcfeffffcc7,
      0x2fc83ffbfcfeffffcc6,0x2fc87ffbfcfeffffca6,2,0x2f893ffbfcfeffffcc6,2,2,0x2f8a3fbafefeffffcc7,2,2,0x2f8a3fbafffeffffcc6,0x2f8a3fbaffffffffca6,0x2f8b3fbaffffffffca5,
      2,0x2c883efafcfeffffd09,0x2cc83ffafcfeffffd07,0x2dc83ffbfcfeffffcc7,0x2dc93ffbfcfeffffcc6,2,2,0x2dc87ffafcfeffffcc7,2,2,0x2e883ffafcfeffffd07,0x2f883ffbfcfeffffcc7,
      0x2f893ffbfcfeffffcc6,2,2,2,0x2c883cbefcfeffffd29,0x2c8c3cbefcfeffffd28,0x2c9c7cbefcfeffffce8,2,2,0x4401432ddf6ffffdcd,0x4c01432dff6ffffd8d,0x6c01432fff6ffffd8b,
      0x26c01432fff6ffffd6b,0x3ee03432fff6ffffd67,0x3ff03432fff6ffffd27,2,2,0x3ee83c32fff6ffffd27,2,2,0x3efa3432fff6ffffd07,2,2,2,
      0x3ee03e32fff6ffffd27,2,2,0x27c21632fff6ffffd0b,0x37c31732fff6ffffd08,0x37d31732fff6ffffce8,0x37f71732fff6ffffce6,0x37ff1732fff6ffffcc6,2,2,2,0x37c31773fff6ffffcc8,
      0x37c317f3fff6ffffcc7,0x37c31ff3fff6ffffca7,2,0,0x3fe23632fff6ffffd07,0x3ff23632fff6ffffce7,2,0x3fea3e32fff6ffffcc7,2,2,0x3ffa3632fff6ffffcc7,2,
      2,0x3fe23e32fff6ffffce7,2,0x27e39632fff6ffffd08,2,0x27ebd632fff6ffffcc8,0x27efd632fff6ffffcc7,2,2,0x27fb9632fff6ffffcc8,0x37ff9632fff6ffffcc6,2,
      0,2,0x27c237b2fff6ffffd08,0x27c237f3fff6ffffcc8,0,0x27c337f3fff6ffffcc7,2,0x27c23ff2fff6ffffcc8,0,0x2fc23ffafff6ffffcc6,2,0x2fca3ffafff6ffffca6,
      2,0x27c23fb2fff6ffffce8,0x2fc23fbafff6ffffce6,0x2fca3fbefff6ffffca6,0x2fce3fbefff6ffffca5,2,2,0x2fca3fbafff6ffffcc6,2,0xec094b2dff6ffffd89,0x2fc296b2dff6ffffd09,2,
      2,0x2fe396b2dff6ffffd07,2,0x2ffb96b2dff6ffffcc7,2,2,0x2fc2b7b2dff6ffffd07,0x2fc2b7f3dff6ffffcc7,0,0x2fc3b7f3dff6ffffcc6,2,0x2fc2bfb2dff6ffffce7,
      0x2fc2bfbadff6ffffce6,0x2fcabfbedff6ffffca6,0x2fcebfbedff6ffffca5,2,2,0x2ec89cb2dff6ffffd29,2,2,0x2ec8bcbadff6ffffd27,0x2ec8bebadff6ffffd07,0x2ec8bfbadff6ffffd06,0x2fc8bffbdff6ffffca6,
      0,0x2fc9bffbdff6ffffca5,2,2,0x2ec8bcbedff6ffffd07,0x2eccbcbedff6ffffd06,0x2edcfcbedff6ffffcc6,2,0x2eddfcbedff6ffffcc5,2,0xecad4b2dff6ffffd29,0xecfd4b2dff6ffffd27,
      2,0xedfd4b6dff6ffffce7,2,0xedfd4bedff6ffffce6,0xedfdcbedff6ffffcc6,0xedffcbedff6ffffcc5,0x2edffebedff6ffffc85,0x2edfffbedff6ffffc84,2,2,0xeebd4b2dff6ffffd27,2,
      0x2efbd4b2dff6ffffce7,2,2,2,0xec09ef2dff6ffffd29,0xec09ff2dff6ffffd28,0xfc09ff3dff6ffffce8,0xfc19ff3dff6ffffce7,2,0x1fc19ff3dff6ffffce6,0x3fd19ff3dff6ffffca6,2,
      2,2,0xec0bff2dff6ffffd27,0xfc0bff3dff6ffffce7,0xfc1bff3dff6ffffce6,2,2,0x2ec0bff2dff6ffffd07,2,0xec0befadff6ffffd27,0x2ec0befadff6ffffd07,2,
      0xec8befedff6ffffce7,0xeccbefedff6ffffce6,0xedcfefedff6ffffca6,2,0xeddfefedff6ffffca5,2,2,0x5401432dff7ffffd6d,0x7401432fff7ffffd6b,0x27401432fff7ffffd4b,0x3f603432fff7ffffd47,0x3f703432fff7ffffd27,
      2,0x3fe83c32fff7ffffce7,2,2,2,0x3f7a3432fff7ffffce7,2,2,2,0x3f603e32fff7ffffd07,2,2,
      0x27c21632fff7ffffceb,0x2fc296b2fff7ffffce8,2,2,2,0x3fe23632fff7ffffce7,0x3ff23632fff7ffffcc7,2,2,2,0x3fe23e32fff7ffffcc7,2,
      0x27e39632fff7ffffce8,2,2,2,0x27c237b2fff7ffffce8,2,2,0x27c23fb2fff7ffffcc8,0x2fc23fbafff7ffffcc6,2,0x2fca3fbafff7ffffca6,2,
      0x5411432dff7ffffd6c,0x5535433dff7ffffcec,0x773d433dff7ffffce9,2,2,2,0x557d433dff7ffffcea,2,2,0x15775433dff7ffffce9,2,2,
      0x35775433dff7ffffcc9,2,0x5535533dff7ffffceb,2,0x17411532dff7ffffd69,0x37c31732dff7ffffce9,2,2,0x37e39732dff7ffffce7,2,2,0x37c337b2dff7ffffce7,
      2,0x37c33fb2dff7ffffcc7,2,0x37511532dff7ffffd29,2,0x37751532dff7ffffd27,0x377f1532dff7ffffce7,2,0x377f9532dff7ffffce6,0x37ffd532dff7ffffca6,0,2,
      0x377d5536dff7ffffcc7,2,0x377dd536dff7ffffcc6,2,0x377d553edff7ffffcc6,0x377d5d3edff7ffffca6,2,0x17535533dff7ffffce9,0x1773d533dff7ffffce7,2,2,0x1757d533dff7ffffce7,
      2,2,0x17775533dff7ffffce7,2,2,0,0x17411773dff7ffffd09,0x174137f3dff7ffffd07,0x17c13ff3dff7ffffcc7,2,2,0x37413ff3dff7ffffcc7,
      2,2,0x174117f3dff7ffffd08,0x17c11ff3dff7ffffcc8,2,0x1fc19ff3dff7ffffcc6,2,2,0,0x5c05472ddf6ffffd4d,0xfc0d4f2ddf6ffffd49,2,
      0x2fc8dcf2ddf6ffffce9,2,2,0x2fc8fcfaddf6ffffce7,0x2fc8fefaddf6ffffcc7,0x2fc8fffaddf6ffffcc6,0x2fc8fffbddf6ffffca6,0x2fc9fffbddf6ffffca5,2,0x2fc8fcfeddf6ffffcc7,0x2fccfcfeddf6ffffcc6,0x2fdcfcfeddf6ffffca6,
      2,0xfcad4f2ddf6ffffd09,0xfebd4f2ddf6ffffd07,2,0x2ffbd4f2ddf6ffffcc7,2,2,2,0xfc0def2ddf6ffffd09,0xfc0fff2ddf6ffffd07,0xfc0fff3ddf6ffffce7,0xfc1fff3ddf6ffffce6,
      2,0x2fc0fff2ddf6ffffce7,2,0xfc0fefaddf6ffffd07,0x2fc0fefaddf6ffffce7,2,0xfc8fefeddf6ffffcc7,0xfccfefeddf6ffffcc6,0xfdcfefeddf6ffffca6,2,2,0x17c15572ddf6ffffd49,
      2,0x37d15572ddf6ffffd09,2,0x37f55572ddf6ffffd07,0x37ff5572ddf6ffffcc7,2,2,0x37fd5576ddf6ffffcc7,2,0x37fd557eddf6ffffcc6,0x37fd5d7eddf6ffffca6,2,
      2,0x17c15773ddf6ffffd09,0x17c177f3ddf6ffffd07,0x17c17ff3ddf6ffffce7,2,0x37c17ff3ddf6ffffcc7,2,2,0,0x5c5d472ddf6ffffd4a,0x5cfd472ddf6ffffd0a,0x7efd472ddf6ffffd08,
      0x27ffd472ddf6ffffcc8,2,2,2,2,2,0x5ddd476ddf6ffffcea,2,0x15fdd476ddf6ffffce8,2,0x35fdd476ddf6ffffcc8,2,
      0x5ddd47eddf6ffffce9,0x5dddc7eddf6ffffcc9,0xdddfcfeddf6ffffcc6,2,0xdddfefeddf6ffffca6,2,0x2dddfcfeddf6ffffca6,2,0x5c055f2ddf6ffffd4b,0x5c05ff2ddf6ffffd0b,0x7c07ff2ddf6ffffd09,0x27c07ff2ddf6ffffce9,
      2,2,0xdc07ffaddf6ffffd08,0x2dc07ffaddf6ffffce8,2,0xdc87ffeddf6ffffcc8,0xdcc7ffeddf6ffffcc7,0xddc7ffeddf6ffffca7,2,2,0x2dc87ffaddf6ffffcc8,2,
      2,0x5c057f3ddf6ffffd0b,0x7c077f3ddf6ffffd09,0x27c07ff3ddf6ffffcc9,0x2fc07ffbddf6ffffcc7,2,0x2fc87ffbddf6ffffca7,2,2,2,0x5c157f3ddf6ffffd0a,2,
      0x4041432dc7effffdce,0x40c1432dc7effffdae,0xc2c943adc7effffdaa,0x2c3e943adc7effffd4a,0x3c3f943adc7effffd48,0x3d3fd43bdc7fffffcc8,0x3d7fd43bdc7fffffcc7,2,2,0x3d3fd53bdc7fffffcc7,2,0x3d3fd43bdd7fffffcc7,
      0x3d3fd43bdf7fffffca7,2,0x3d3f943adc7effffd28,2,0x2e3f943adc7effffd48,0x2f3fd43bdc7fffffcc8,0x2f7fd43bdc7fffffcc7,2,2,0x2f3fd53bdc7fffffcc7,2,0x2f3fd43bdd7fffffcc7,
      0x2f3fd43bdf7fffffca7,0x2f3fd43bffffffffca5,0x2fbfd43bffffffffc85,2,0,0x2fbf963ade7effffcc8,2,2,2,2,2,0xcaed43adc7effffd4a,
      0xcefd43adc7effffd48,0xdffd43bdc7fffffcc8,0x1dffd43bdc7fffffcc7,0x3dffd43bdc7fffffca7,2,2,0xdffd53bdc7fffffcc7,2,0xdffd43bdd7fffffcc7,0xdffd43bdf7fffffca7,2,0xdefd47adc7effffd08,
      2,0xdefd5fadc7effffd06,0xdefdffadc7effffcc6,2,0xdeffffadc7effffcc5,0x2deffffadc7effffca5,2,0xdefd7fbdc7effffcc6,2,0,0xeafd43adc7effffd48,0xfbfd43bdc7fffffcc8,
      0x1fbfd43bdc7fffffcc7,0x3fbfd43bdc7fffffca7,0x3fbff43bfc7fffffca5,2,0x3fbff43bfe7fffffc85,2,2,0xfbfd53bdc7fffffcc7,2,0xfbfd43bdd7fffffcc7,0xfbfd43bdf7fffffca7,0xfbfd43bffffffffca5,
      0,0x2fbfd43bffffffffc85,2,0x2fafd63ade7effffcc8,2,2,2,2,2,0x2cac9c3adc7effffd4a,2,2,
      0x2cacbcbadc7effffd48,0x2cacbebadc7effffd28,0x2eacbfbadc7effffd26,0x2facbffbdc7effffcc6,0x2fecbffbdc7effffcc5,0x2fecfffbdc7effffca5,0x2fedfffbdc7effffca4,2,0x2fadbffbdc7effffcc5,2,2,0x2faebfbade7effffcc6,
      2,0x2fafbfbade7effffcc5,2,2,0x2cacbefadc7effffd08,0x2cecbffadc7effffd06,0x2decbffbdc7effffcc6,0x2dedbffbdc7effffcc5,2,2,0x2decfffadc7effffcc6,2,
      0x2dedfffadc7effffcc5,2,0x2eacbffadc7effffd06,0x2facbffbdc7effffcc6,0x2fadbffbdc7effffcc5,2,2,0x2faebffade7effffca6,2,0x2fafbffade7effffca5,2,2,
      0xc2c9c3edc7effffd6a,0,0xc2cbcbedc7effffd68,0x2c2cbebedc7effffd28,0x2e2cbfbedc7effffd26,0x2f2cbfffdc7effffcc6,0x2f6cbfffdc7effffcc5,0x2fecffffdc7effffc85,0x2fecffffdcfeffffc84,0x2fecffffdefeffffc64,2,0x2fedffffdc7effffc84,
      2,0x2f2dbfffdc7effffcc5,2,2,0x2faebfbede7effffca6,2,2,0x2fafbfbede7effffca5,2,2,2,0xcacbefedc7effffd08,
      0xcecbffedc7effffd06,0xdecbfffdc7effffcc6,0xdedbfffdc7effffcc5,2,2,0xdecfffedc7effffcc6,2,0xdedfffedc7effffcc5,2,0xeacbffedc7effffd06,0xfacbfffdc7effffcc6,0xfadbfffdc7effffcc5,
      2,2,2,2,0x41c5436dc7effffd4e,0xc3cd43edc7effffd4a,0x2c3ed43edc7effffd0a,0x2e3fd43edc7effffd08,2,2,2,0xcbed43edc7effffd0a,
      0xebfd43edc7effffd08,2,2,2,0x2cbcdc3edc7effffcea,2,2,0x2cbcfcbedc7effffce8,0x2cbcfebedc7effffcc8,0x2ebcffbedc7effffcc6,2,2,
      2,0xc3cdc3edc7effffd2a,0xc3cfcbedc7effffd28,0x2c3cfebedc7effffce8,0x2e3cffbedc7effffce6,2,2,2,0xcbcfefedc7effffcc8,0xcfcfffedc7effffcc6,2,0xdfcfffedc7effffca6,
      2,0xebcfffedc7effffcc6,2,2,2,0x143d5436dc7effffd4b,0x343f5436dc7effffd0b,0x363fd436dc7effffd09,0x36bfd436dc7effffce9,2,2,0x3e3f7436fc7effffd07,
      0x3ebf7c36fc7effffcc7,2,2,2,0x3e3f7e36fc7effffcc7,2,2,0x3e3f7436fe7effffce7,2,2,0x353d5436dc7effffd0b,0x3f3d7436fc7effffd07,
      0x3fbd7c36fc7effffcc7,2,2,2,0x3f3d7e36fc7effffcc7,2,2,0x3f3d7436fe7effffce7,2,0x377d5536dd7effffd07,2,0x37fd5576dd7effffcc7,
      2,0x37fd55f6dd7effffcc6,2,2,0x377d5536df7fffffcc7,2,0,0x45dd436dc7effffd4b,0x4dfd436dc7effffd0b,0x6ffd436dc7effffd09,0x26ffd436dc7effffce9,2,
      2,0xedfd4b6dcfeffffd07,2,0x2edfdcb6dcfeffffcc7,2,2,2,0xedfd4b6defeffffce7,2,2,0x5ddd476dc7effffceb,0xfddd4f6dcfeffffce7,
      2,2,2,0xfddd4f6defeffffcc7,2,0x17ddd576dd7effffce7,2,0x37ddd576dd7effffcc7,2,2,2,0x5ddd5f6dc7effffce9,
      2,2,0x41c543edc7effffd4d,0x41c5c3edc7effffd2d,0xc1c7cbedc7effffd2a,0x2c1c7ebedc7effffcea,0x2e1c7fbedc7effffce8,2,2,0x3e3c7ebefc7effffce6,0x3f3c7ebefc7effffcc6,2,
      2,0x3e3e7ebefc7effffcc6,2,0x3e3c7ebefe7effffcc6,2,0xc9c7efedc7effffcca,0xcdc7ffedc7effffcc8,2,0xddc7ffedc7effffca8,2,0xe9c7ffedc7effffcc8,2,
      2,0xedcfefedcfeffffcc6,0xfdcfefedcfeffffca6,2,2,0xedefefedcfeffffca6,2,0xedcfefedefeffffca6,2,0x2c9c7cbedc7effffcea,0x3ebc7cbefc7effffce6,0x3fbc7cbefc7effffcc6,
      2,2,0x3ebe7cbefc7effffcc6,2,0x3ebc7cbefe7effffcc6,2,0x2edcfcbedcfeffffce6,0x2fdcfcfedcfeffffca6,2,0x2fdcfdfedcfeffffca5,2,2,
      0x2edefcbedcfeffffcc6,2,0x2edcfcbedefeffffcc6,2,0x1c441432dc76ffffdcc,0x3ccc1c32dc76ffffd4c,0x3eec3c32fc76ffffd48,2,0x3efe3c32fc76ffffd08,0x3eff3c32fc76ffffd07,2,2,
      0x3eec3e32fc76ffffd28,2,0x3eec3c32fe76ffffd28,2,0x3ecc9cb2dcf6ffffd48,2,0x3ecedcb2dcf6ffffd08,0x3ecfdcb2dcf6ffffd07,2,2,0x3ecc9ef2dcf6ffffd08,0x3ecc9ff2dcf6ffffd07,
      0x3fcc9ff3dcf6ffffcc7,0x3fcd9ff3dcf6ffffcc6,2,2,2,0x3ecc9cb2def6ffffd28,2,0x3cec9c3adc7effffd48,0x3cfe9c3adc7effffd08,0x3cff9c3adc7effffd07,2,2,
      0x3ceedc3adc7effffd08,0x3cefdc3adc7effffd07,2,2,2,0,0x3ccc3cbadc76ffffd49,0x3ccc3ebadc76ffffd29,0x3ecc3fbadc76ffffd27,0x3fcc3ffbdc76ffffcc7,0,0x3fcd3ffbdc76ffffcc6,
      2,2,0x3fce3fbade76ffffcc7,2,2,2,0x3ccc3efadc76ffffd09,0x3ccc3ffadc76ffffd08,0x3dcc3ffbdc76ffffcc8,0x3dcd3ffbdc76ffffcc7,2,2,
      0x3ecc3ffadc76ffffd07,0x3fcc3ffbdc76ffffcc7,0x3fcd3ffbdc76ffffcc6,2,2,2,2,0x3d541432dc76ffffd6c,0x3f743432fc76ffffd68,0x3ff63632fe76ffffce8,2,2,
      2,2,0x3f7e3432fc76ffffd28,2,2,0x3f743e32fc76ffffd28,2,2,0x3f743432fe76ffffd48,2,0x3f551532dd76ffffd68,0x3fd71732df76ffffce8,
      2,2,2,2,0x3f575533dd77ffffce8,2,0x3f57d533dd77ffffce7,2,0,0,0x3f551773dd76ffffd08,2,
      0x3f5517f3dd76ffffd07,0x3fd51ff3dd76ffffcc7,2,2,0,0x3f551532df77ffffd28,2,0,0x3d751432dc76ffffd6a,0x3d7f1432dc76ffffd2a,0x3d7f943adc7effffd27,0x3dffd43adc7effffce7,
      0,2,0x3d7f9c3edc7effffce7,0,2,0,0x3f7f9432dc76ffffd28,0x3fffd432dc76ffffce8,0,0x3fffd4b2dcf6ffffce6,2,0x3fffd4b2def6ffffcc6,
      2,0x3fff9632de76ffffcc8,0x3fff96b2def6ffffcc6,2,0,2,2,0x3d775433dc77ffffcea,0x3f77d433dc77ffffce8,2,2,0x3d77d433dc77ffffce9,
      2,0x3d775533dc77ffffce9,2,0x3d775433dd77ffffce9,0x3d775433df77ffffcc9,0x3f775433fff7ffffcc6,0x3ff75433fff7ffffca6,2,0,2,0x1dc45472dc76ffffd4c,0x1fc4d4f2dcf6ffffd48,
      2,0x1fced4f2dcf6ffffd08,2,2,0x1fc4def2dcf6ffffd08,2,2,0x1fc4d4f2def6ffffd28,2,0x1fc55572dd76ffffd48,2,2,
      0x1fc55773dd76ffffd08,2,0,0x1fc55572df77ffffd08,2,0,0x1dc5d472dc76ffffd4a,0x1dcfd472dc76ffffd0a,0x1fefd472dc76ffffd08,0x3fffd472dc76ffffcc8,0,0x3ffff472fc76ffffcc6,
      2,0x3ffff472fe76ffffca6,2,2,0x1defd47adc7effffd07,0x3dffd47adc7effffcc7,0,2,0x1defdc7edc7effffcc7,0,2,0,
      2,0x1dc455f2dc76ffffd4a,0x1dc45ff2dc76ffffd0a,0x1fc47ff2dc76ffffd08,0x3fc47ff2dc76ffffce8,0x3fe47ff2fc76ffffce6,2,0x3fe47ff2fe76ffffcc6,2,2,0x1dc47ffadc76ffffd08,0x3dc47ffadc76ffffce8,
      2,0x1dcc7ffedc76ffffcc8,0,2,0x1dc457f3dc76ffffd0a,0x1fc477f3dc76ffffd08,0x3fc47ff3dc76ffffcc8,0x3fc47ffbdc76ffffcc7,2,0x3fe47ff3fc76ffffcc6,2,0x3fe47ff3fe76ffffca6,
      2,2,0x1dc557f3dc76ffffd09,2,0x1c5c5436dc76ffffd4c,0x1c7cd43edc7effffd48,0x3c7ed43edc7effffd08,2,2,0x1cfed43edc7effffd08,2,2,
      0x1c7cdc3edc7effffd28,2,0,0x1c7d5436dc76ffffd4a,0x3c7f5436dc76ffffd0a,0x3e7fd436dc76ffffd08,0x3effd436dc76ffffce8,0x3effd4b6dcf6ffffce6,2,0x3effd4b6def6ffffcc6,2,2,
      0x3e7f7436fc76ffffd07,2,0x3e7f7e36fc76ffffcc7,2,2,0x3e7f7436fe76ffffce7,2,2,0x1c5dd436dc76ffffd4a,0x1cdfd436dc76ffffd0a,0x1effd436dc76ffffd08,0x3effd436dc76ffffce8,
      0x3efff436fc76ffffce6,0x3efffe36fc76ffffca6,2,2,0x3efff436fe76ffffcc6,2,2,0x1edfd4b6dcf6ffffd07,2,2,0x1edfd4b6def6ffffce7,2,
      2,0x1c5c543edc76ffffd4b,0x1c5c5c3edc76ffffd2b,0x1c5c7cbedc76ffffd29,0x3c5c7ebedc76ffffce9,0x3e5c7fbedc76ffffce7,2,2,0x3e7c7ebefc76ffffce6,2,0x3e7e7ebefc76ffffcc6,2,
      0x3e7c7ebefe76ffffcc6,2,0x1cdc7efedc76ffffcc9,0x1cdc7ffedc76ffffcc8,2,0x1edc7ffedc76ffffcc7,2,2,0x1edcfefedcf6ffffcc6,2,0x1edefefedcf6ffffca6,2,
      0x1edcfefedef6ffffca6,2
    ] = some [] := by decide +kernel

private theorem chunk_2 :
    checkFlat 19 27 false 0x40044cb4dcfdfff 14 17 5 [
      0x3001132f3f3f7ffdce,0x3801132fbf3f7ffd8e,0xb801132fffbffffd8a,0xf801132ffffffffd4a,0xf841132ffffffffd49,0xf9c5136ffffffffcc9,0xfbcd13effffffffcc6,2,0xfbed13effffffffca6,0xfbfd13effffffffca5,2,0xfbcd93effffffffca6,
      2,0x1fbd5136ffffffffcc6,2,2,0x3fbd5136ffffffffca6,0x3fbd7136ffffffffca5,2,0xfddd136ffffffffcc6,0xfdfd136ffffffffca6,0xfffd136ffffffffca5,0x2fffd136ffffffffc85,2,
      2,0xfddd176ffffffffca6,2,0xf9c553effffffffcc7,0xf9c5d3effffffffca7,0xf9c7dbeffffffffca5,2,2,2,2,0xb881132ffffffffd4a,0xb8c1132ffffffffd49,
      0xf9c5136ffffffffcc9,0x1fbd5136ffffffffcc6,2,2,0x3fbd5136ffffffffca6,0x3fbd7136ffffffffca5,2,0xfddd136ffffffffcc6,0xfdfd136ffffffffca6,0xfffd136ffffffffca5,0x2fffd136ffffffffc85,2,
      2,0xfddd176ffffffffca6,2,0x1fdc5536ffffffffcc6,0x3fdc5536ffffffffca6,2,0x1fdc5576ffffffffca6,0x1fdc55f6ffffffffca5,2,2,0xf9c553effffffffcc7,0xf9c5d3effffffffca7,
      0xf9c7dbeffffffffca5,2,2,2,2,0xb801932fffbffffd6a,2,0x2f881932fffbffffd0a,2,0x3fa83932fffbffffd07,0x3fb83932fffbffffce7,2,
      0x3fba3932fffbffffcc7,2,2,0x3fa83b32fffbffffce7,0x3fa83bb2fffbffffce6,0x3fa83bf2fffbffffcc6,2,2,2,0xbc091b2fbf3f7ffd8a,0xfc0d1f2fbf3f7ffd2a,2,
      0xfc5d1f2fbf3f7ffd28,0xfd7d1f3fbf3f7ffcc8,0xff7d1f3fbf3f7ffcc7,2,0x1ff7d1f3fbf3f7ffcc6,2,0x3ff7d1f3fbf3f7ffca6,0x3ff7f1f3fbf3f7ffca5,2,0,2,0xfc0d5f2fbf3f7ffd29,
      0xfc0ddf6fbf3f7ffce9,0xfc0fdfefbf3ffffce6,0x2fc0fffefbf3ffffca6,0,2,0xfc8fdfefbf3ffffcc6,2,0,0xfc4ddfefbf3f7ffce7,0xfccddfefbf3f7ffcc7,0xfecddfefbfbf7ffcc5,2,
      0xfecddfefbfff7ffca5,2,2,0x2fc899b2fbf3f7ffd0a,2,0x3fe8b9b2fbf3f7ffd07,0x3ff8b9b2fbf3f7ffce7,2,0x3ffab9b2fbf3f7ffcc7,2,0x3ffbb9b2fbf3f7ffcc6,2,
      2,2,2,0xbcad1b2fbf3f7ffd2a,0xbcfd1b2fbf3f7ffd28,0xbdfd1b3fbf3f7ffce8,0x1bffd1b3fbf3f7ffce6,0x3bffd1b3fbf3f7ffcc6,0x3bfff1b3fbf3f7ffcc5,0x3bfffbb3fbf3f7ffc85,2,0,
      0x3fffd1b3fbf3f7ffca6,0x3ffff1b3fbf3f7ffca5,2,2,0,2,0xbebd1b2fbf3f7ffd28,0xbfbd1b3fbf3f7ffce8,0x1bffd1b3fbf3f7ffce6,2,0x3fffd1b3fbf3f7ffca6,0x3ffff1b3fbf3f7ffca5,
      2,2,0,0x2bfbd1b2fbf3f7ffce8,0x3bffd1b2fbf3f7ffce6,2,0x3fffd1b2fbf3f7ffcc6,2,0x3bfbf1b2fbf3f7ffce6,0x3ffbf1b2fbf3f7ffcc6,2,0x3bfbfbb2fbf3f7ffca6,
      2,0,2,0xbc09bf2fbf3f7ffd2a,0xbc09ff2fbf3f7ffd29,0xfc09ff6fbf3f7ffce9,0xfc49ffefbf3f7ffce7,0xfcc9ffefbf3f7ffcc7,0xfec9ffefbfbf7ffcc5,2,0xfec9ffefbfff7ffca5,2,
      2,0x1fc49ff6fff3f7ffce6,0x3fd49ff6fff3f7ffca6,2,2,2,0x1fc49ff6fff7f7ffcc6,0x1fc49ff6fffff7ffcc5,0x1fcc9ff6fffff7ffca5,2,0xbc0bbf2fbf3f7ffd29,0x2bc0bbf2fbf3f7ffd09,
      0x3be0bbf2fbf3f7ffd07,0x3ff0bbf2fbf3f7ffcc7,2,0x3ff5bbf2fbf3f7ffcc5,2,2,0x3bfabbf2fbf3f7ffca7,0x3bffbbf2fbf3f7ffca5,2,2,2,0x3bfbbbf2fbf3f7ffca6,
      2,2,0x23001132fbf3f7ffd8e,0x2b001132fffbffffd8a,0x2f001132ffffffffd4a,0x2f041132ffffffffd49,0x2f1c5136ffffffffcc9,0x2f3cd13effffffffcc6,0x2f3ed13effffffffca6,0x2f3fd13effffffffca5,2,2,
      0x2f3cd93effffffffca6,2,0x3f3d5136ffffffffcc6,0x3f3f5136ffffffffca6,0x3f3fd136ffffffffca5,0x3fbfd136ffffffffc85,2,2,0,0x2f5dd136ffffffffcc6,2,2,
      2,0x2f1c553effffffffcc7,0x2f1c5d3effffffffca7,0x2f1c7dbeffffffffca5,2,2,2,2,0x2b081132ffffffffd4a,0x2b0c1132ffffffffd49,0x2f1c5136ffffffffcc9,0x3f3d5136ffffffffcc6,
      0x3f3f5136ffffffffca6,0x3f3fd136ffffffffca5,0x3fbfd136ffffffffc85,2,2,0,0x2f5dd136ffffffffcc6,2,2,2,0x3f5c5536ffffffffcc6,0,
      2,2,0x2f1c553effffffffcc7,0x2f1c5d3effffffffca7,0x2f1c7dbeffffffffca5,2,2,2,2,0x2b001932fffbffffd6a,2,0x2f881932fffbffffd0a,
      2,0x2fc899b2fffbffffd07,0x2fc8d9f2fffbffffcc7,2,0x2fc8ddf2fffbffffcc6,0x2fc8ddf6fffbffffca6,2,0x2fcad9b2fffbffffcc7,2,2,0x2fc89bf2fffbffffcc7,0x2fc89ff2fffbffffcc6,
      0x2fc89ff6fffbffffca6,2,2,2,2,0x3b203132fbf3f7ffd8a,0x3f303132fbf3f7ffd4a,2,0x3f353132fbf3f7ffd48,0x3f3d7136fbf7f7ffcc8,2,0x3f7df136fbf7f7ffcc6,
      2,2,0x3f3d753efbf7f7ffcc6,0x3f3d7d3efbf7f7ffca6,2,2,2,0x3f377133fbf3f7ffce8,0x3f37f133fbf3f7ffce7,0x3fbff133fbf3f7ffca7,0x3fbff13bfbfbf7ffca5,2,
      0x3fbff13bfbfff7ffc85,2,0x3ffff1b3fbf3f7ffca5,0x3ffff1f3fbf3f7ffc85,0x3ffff5f3fbf3f7ffc84,2,2,0x3f77f133fbf3f7ffce6,0x3ffff133fbf3f7ffca6,2,0x3ffff1b3fbf3f7ffca5,2,
      0x3ff7f173fbf3f7ffca6,0x3ff7f1f3fbf3f7ffca5,2,2,0,0x3fa83932fbf3f7ffd0a,2,0x3fe8b9b2fbf3f7ffd07,0x3fe8f9f2fbf3f7ffcc7,2,0x3fe8fdf2fbf3f7ffcc6,0x3fe8fdf6fbf3f7ffca6,
      2,0x3feaf9b2fbf3f7ffcc7,2,0x3febf9b2fbf3f7ffcc6,2,0x3fe8bbf2fbf3f7ffcc7,0x3fe8bff2fbf3f7ffcc6,0x3fe8bff6fbf3f7ffca6,2,0,2,2,
      0x3b3a3132fbf3f7ffd2a,0x3b3f3132fbf3f7ffd28,2,0x3b3f7133fbf3f7ffce8,0x3b7ff133fbf3f7ffce6,0x3bfff133fbf3f7ffcc6,0x3bfff1b3fbf3f7ffcc5,2,2,0,2,0x3b3bb132fbf3f7ffd28,
      0x3b3bf133fbf3f7ffce8,0x3b7ff133fbf3f7ffce6,2,2,0,0x3bbbf132fbf3f7ffce8,0x3bfff132fbf3f7ffce6,2,0x3ffff172fbf3f7ffca6,2,2,0x3bfbf1b2fbf3f7ffce6,
      0x3ffbf1f2fbf3f7ffca6,2,0x3ffbf5f2fbf3f7ffca5,2,2,0x3b203b32fbf3f7ffd4a,2,0x3b203bb2fbf3f7ffd49,0x3ba03bf2fbf3f7ffd09,0x3be03ff2fbf3f7ffd07,0x3fe03ff6fbf3f7ffcc7,0x3fe43ffefbf3f7ffcc5,
      0x3fec3ffefbf3f7ffca5,2,2,0x3fe43ff6fff3f7ffcc5,2,0x3fe43ff6fff7f7ffca5,0x3fe43ff6fffff7ffca4,0x3fec3ff6fffff7ffc84,2,0x3fe07ff2fbf3f7ffcc7,0x3fe47ff2fff3f7ffcc5,2,
      0x3fe47ff2fff7f7ffca5,0x3fe47ff2fffff7ffca4,0x3fec7ff2fffff7ffc84,2,2,0x3be0bbf2fbf3f7ffd07,0x3fe0fbf2fbf3f7ffcc7,2,0x3fe5fbf2fbf3f7ffcc5,2,2,0x3beafbf2fbf3f7ffca7,
      0x3beffbf2fbf3f7ffca5,2,2,0x3bebfbf2fbf3f7ffca6,2,2,0x23821332f3f3f7ffd4e,0x2bc293b2f3f3f7ffd4a,0x2fc2d3f2f3f3f7ffcea,2,0x2fc7d3f2f3f3f7ffce8,2,
      2,0x2fc2d7f2f3f3f7ffce9,2,2,0x2bcad3b2f3f3f7ffd0a,0x2bcfd3b2f3f3f7ffd08,0x2bdfd3b3f3f3f7ffcc8,0x3bffd3b3f3f3f7ffcc6,0,0x3fffd3b3f3f3f7ffca6,2,0,
      2,2,0x2bc29bf2f3f3f7ffd0a,0x2bc29ff2f3f3f7ffd09,0x2fc29ff6f3f3f7ffcc9,0x2fc69ffef3f3f7ffcc7,0x2fce9ffef3f3f7ffca7,0x2fee9ffef3fbf7ffca5,0x2ffe9ffef3fbf7ffc85,2,2,2,
      0x3fc69ff6f7f3f7ffcc6,0x3fd69ff6f7f3f7ffca6,2,2,2,2,0x3ba23332f3f3f7ffd4a,0x3fb23332f3f3f7ffd0a,2,0x3fb73332f3f3f7ffd08,2,0x3fb77333f3f3f7ffcc8,
      0x3ff7f333f3f3f7ffcc6,0x3ffff333f3f3f7ffca6,2,0x3ff7f373f3f3f7ffca6,2,0,2,0x3bba3332f3f3f7ffd0a,0x3bbf3332f3f3f7ffd08,2,0x3bbf7333f3f3f7ffcc8,0x3bfff333f3f3f7ffcc6,
      0,2,0,2,0x3ba23b32f3f3f7ffd2a,2,0x23a39332f3f3f7ffd4b,0x23b3d333f3f3f7ffceb,0x23f7d333f3f3f7ffce9,2,2,0x33b7d333f3f3f7ffce9,
      2,0x37b7d333f3f3f7ffcc9,2,0,0x23abd332f3f3f7ffd0b,0x23efd332f3f3f7ffd09,2,0x27efd372f3f3f7ffcc9,2,0x27efd7f2f3f3f7ffcc7,0x27efdff2f3f3f7ffca7,2,
      2,0x2bafd33af3fbf7ffd07,2,2,0x2bafdb3ef3fbf7ffcc7,0x2bafdf3ef3fbf7ffcc6,2,2,0x2bafd33afbfff7ffcc7,0x2bafd33afffff7ffcc6,0x2fafd33afffff7ffca6,2,
      2,0x23bb9332f3f3f7ffd0b,0x33bf9332f3f3f7ffd09,2,0x37bf9332f3f3f7ffce9,2,0x2bbf933af3fbf7ffd07,2,2,0x2bbf9b3ef3fbf7ffcc7,0x2bbf9f3ef3fbf7ffcc6,2,
      2,0x2bbf933afbfff7ffcc7,0x2bbf933afffff7ffcc6,0x2fbf933afffff7ffca6,2,2,0x238233b2f3f3f7ffd4c,0x23823bf2f3f3f7ffd0c,0x23c23ff2f3f3f7ffd0a,0x27c23ff6f3f3f7ffcca,0x27c63ffef3f3f7ffcc8,0x27ce3ffef3f3f7ffca8,
      2,2,0x3fc63ff6f7f3f7ffcc6,2,0x3fd63ff6f7f3f7ffca6,2,2,2,0x27c27ff2f3f3f7ffcca,0x3fc67ff2f7f3f7ffcc6,2,0x3fd67ff2f7f3f7ffca6,
      2,2,2,0x27c7fff2f3f3f7ffcc7,0x27cffff2f3f3f7ffca7,2,2,2,0x2b823ffaf3f3ffffd08,0x2f823ffef3f3ffffcc8,0x2f863ffef3f3ffffcc7,2,
      2,0x2b8a3ffef3f3ffffcc8,0x2b8e3ffef3f3ffffcc7,2,2,2,0x2b823ffafbf3ffffce8,0x2b823ffafffbffffce6,0x2f823ffaffffffffca6,0x2f863ffaffffffffca5,2,2,
      0x2b8a3ffaffffffffca6,0x2b8e3ffaffffffffca5,2,2,0x23823bb2f3f3f7ffd2c,0x2b823fbaf3f3ffffd28,0x2f823ffef3f3ffffcc8,0x2fc23ffef3f3ffffcc7,0x2fc27ffef3f3ffffca7,2,0x2f863ffef3f3ffffcc7,2,
      2,0x2b8a3fbef3f3ffffce8,0x2b8e3fbef3f3ffffce7,2,2,0x2f8a3fbafbf3ffffcc8,2,2,0x2f8a3fbafffbffffcc6,0x2f8a3fbaffffffffca6,0x2f8e3fbaffffffffca5,2,
      0x2f8a3fbaffffffffca6,0x2f8e3fbaffffffffca5,2,0x2b823fbafbf3ffffd08,0x2b823fbafffbffffd06,0x2f823fbaffffffffcc6,0x2f863fbaffffffffcc5,2,2,0x2b8a3fbaffffffffcc6,0x2b8e3fbaffffffffcc5,2,
      2
    ] = some [] := by decide +kernel

private theorem chunk_3 :
    checkFlat 19 24 false 0x40044cb4dcfdfff 14 17 5 [
      0x1401132d7f3f7ffdce,0x1c01132dff3f7ffd8e,0x9c01132fffbffffd8a,0x29c01132fffbffffd6a,2,0x9c81132ffffffffd4a,0x9cc1132ffffffffd49,0xddc5136ffffffffcc9,0x1dfd5136ffffffffcc6,2,2,0x3dfd5136ffffffffca6,
      2,0xdddd136ffffffffcc7,0xddfd136ffffffffca7,0xfffd136ffffffffca5,0x2fffd136ffffffffc85,2,2,2,0x1ddc5536ffffffffcc7,0x3ddc5536ffffffffca7,2,2,
      0xddc553effffffffcc7,0xddc5d3effffffffca7,0xddc7dbeffffffffca5,2,2,2,2,0x9c01932fffbffffd6a,2,0x2dc81932fffbffffd0a,0x3dcc1d32fffbffffd07,0x3ddc1d32fffbffffce7,
      2,2,0x3dcc1d76fffbffffcc7,0x3dcc1df6fffbffffcc6,0x3dcc1ff6fffbffffca6,2,2,2,2,2,0xbc091b2dff3f7ffd8a,0x2bc293b2dff3f7ffd2a,
      2,0x2be393b2dff3f7ffd28,0x2bf3d3b3dff3f7ffcc8,0x2bf7d3b3dff3f7ffcc7,2,0x3bf7d3b3dff3f7ffcc6,2,0x3ff7d3b3dff3f7ffca6,0x3ff7d7b3dff3f7ffca5,2,0,0x2bfb93b2dff3f7ffce8,
      0x3bff93b2dff3f7ffce6,2,0x3fff93b2dff3f7ffcc6,0x3fff97b2dff3f7ffcc5,2,2,0x2bc2b3b2dff3f7ffd29,0x2bc2bbb2dff3f7ffd09,0x2bc2bfbadff3ffffd06,0x2fc2bffedff3ffffca6,0,0x2fc6bffedff3ffffca5,
      2,2,0x2bcabfbedff3ffffcc6,0x2bcebfbedff3ffffcc5,2,2,0,0x2fc899b2dff3f7ffd0a,0x3fcc9db2dff3f7ffd07,0x3fdc9db2dff3f7ffce7,2,2,
      0x3fcc9df6dff3f7ffcc7,0,2,2,2,2,0xbcad1b2dff3f7ffd2a,0xbcfd1b2dff3f7ffd28,0xbdfd1b3dff3f7ffce8,0x1bffd1b3dff3f7ffce6,0x3bffd1b3dff3f7ffcc6,2,
      0x3fffd1b3dff3f7ffca6,2,0x3fffd5b3dff3f7ffca5,2,0,2,0xbebd1b2dff3f7ffd28,0xbfbd1b3dff3f7ffce8,0x1bffd1b3dff3f7ffce6,2,0x3fffd1b3dff3f7ffca6,2,
      0x3fffd5b3dff3f7ffca5,2,0,0x2bfbd1b2dff3f7ffce8,0x3bffd1b2dff3f7ffce6,2,0x3fffd1b2dff3f7ffcc6,0x3fffd5b2dff3f7ffcc5,2,2,2,0xbc09bf2dff3f7ffd2a,
      0xbc09ff2dff3f7ffd29,0xfc09ff6dff3f7ffce9,0xfc49ffedff3f7ffce7,0xfcc9ffedff3f7ffcc7,0xfec9ffedffbf7ffcc5,2,2,2,0x1fc49ff6dff3f7ffce7,0x3fd49ff6dff3f7ffca7,2,0x3ff59ff6dff3f7ffca5,
      2,2,2,0xbc0bbf2dff3f7ffd29,0x2bc0bbf2dff3f7ffd09,0x3be0bbf2fff3f7ffd06,0x3ff0bbf2fff3f7ffcc6,2,2,0x3bfabbf2fff3f7ffca6,2,2,
      0x3bfbbbf2fff3f7ffca5,2,0,2,0x5401132dff7f7ffd6e,0xd401132ffffffffd6a,0x2d401132ffffffffd4a,2,0xd481132ffffffffd4a,2,0xd401932ffffffffd4a,2,
      0x2dc81932ffffffffcea,2,0x2fc899b2ffffffffce7,2,2,2,2,2,0x5441132dffff7ffd6c,0x54c1132dffff7ffd4c,0xd6c913adffff7ffd48,0x2d7e913adffff7ffce8,
      0x3d7f913adffff7ffce6,2,0,0x2f7f913adffff7ffce6,2,0x2fff933adffff7ffca6,0x2fff93badffff7ffca5,2,2,2,0xdeed13adffff7ffce8,0xdefd13adffff7ffce7,
      0xdffd13bdffff7ffca7,0x1dffd13bdffff7ffca6,0x3dffd13bdffff7ffc86,2,0,0xfefd13adffff7ffce6,0xfffd13bdffff7ffca6,0x1fffd13bdffff7ffca5,0x3fffd13bdffff7ffc85,2,0,0x2fefd33adffff7ffca6,
      2,2,0xfeed1badffff7ffce6,0x2feed3badffff7ffca6,2,0x2feef3badffff7ffca5,0x2feefbbadffff7ffc85,2,2,0x2dec993adffff7ffce8,2,0x2fec99badffff7ffce6,
      0x2fee9bbadffff7ffca6,0x2fef9bbadffff7ffca5,2,2,0x2fec9bfadffff7ffca6,0x2fec9ffadffff7ffca5,2,2,2,0xd6c993edffff7ffd08,0xd6c9d3edffff7ffd07,0xd6c9d7edffff7ffce7,
      0xd6c9dfedffff7ffce6,0xdec9ffedffff7ffca6,0xfecbffedffff7ffca4,0x2fecbffedffff7ffc84,2,0x2feebffedffff7ffc64,2,0x2fefbffedffff7ffc63,2,0xfec9ffedffff7ffca5,0x2fee9ffedffff7ffc65,2,
      0x2fef9ffedffff7ffc64,2,2,0x55c5136dffff7ffcec,0xd7cd13edffff7ffce8,2,2,2,0xd7cd93edffff7ffcc8,2,0x157d5136dffff7ffce9,2,
      2,0x357d5136dffff7ffcc9,2,0x55dd136dffff7ffcea,2,2,0x55c553edffff7ffcea,0x55c5d3edffff7ffcca,0xd5c7dbedfffffffcc6,2,2,2,
      0,2,0x1d441532dff7f7ffd6a,0x3dcc1d32dff7f7ffcea,2,0x3fcc9db2dff7f7ffce7,2,2,2,2,2,0x3d541532dff7f7ffd2a,
      2,0x3d751532dff7f7ffd28,0x3d7f1532dff7f7ffce8,2,0x3f7f9532dff7f7ffce6,0x3fffd532dff7f7ffca6,0,0x3fffd5b2dff7f7ffca5,2,0x3fff9732dff7f7ffca6,0x3fff97b2dff7f7ffca5,2,
      2,0x3d775533dff7f7ffcc8,0x3f77d533dff7f7ffcc6,2,2,0x3d77d533dff7f7ffcc7,2,0,0x1d5c5536dff7f7ffcea,2,0x1d7d5536dff7f7ffce8,2,
      2,0x1d5dd536dff7f7ffce8,2,2,0x1d5c553edff7f7ffce9,0x1d5c5d3edff7f7ffcc9,0x1d5c7dbedff7ffffcc6,2,2,0,0x1d441d76dff7f7ffd0a,2,
      0x1d441df6dff7f7ffd09,0x1dc41ff6dff7f7ffcc9,0x1fc43ff6dff7f7ffcc7,0x3fc43ff6dff7f7ffca7,0x3fe43ff6fff7f7ffca5,2,0,2,0x1fc49ff6dff7f7ffcc7,2,2,0x1d441d7edff7f7ffd09,
      0x1d4c1d7edff7f7ffce9,0x1d6c9d7edffff7ffce6,2,2,0,0x5c05172d7f3f7ffd4e,0xfc0d1f2d7f3f7ffd4a,0x2fc2d3f2d7f3f7ffcea,2,0x2fe3d3f2d7f3f7ffce8,2,2,
      0x2fc2f3f2d7f3f7ffce9,0x2fc2fbf2d7f3f7ffcc9,0x2fc2fffad7f3ffffcc6,0x2fc2fffed7f3ffffca6,0x2fc6fffed7f3ffffca5,2,2,0x2fc2fffadff3ffffca6,2,2,0xfcad1f2d7f3f7ffd0a,0xfebd1f2d7f3f7ffd08,
      0xffbd1f3d7f3f7ffcc8,0x1fffd1f3d7f3f7ffcc6,2,0x3fffd1f3d7f3f7ffca6,2,0,0x2ffbd1f2d7f3f7ffcc8,0x3fffd1f2d7f3f7ffcc6,2,0,2,2,
      0xfc0dbf2d7f3f7ffd0a,0xfc0fbf2d7f3f7ffd09,0x2fc0fbf2d7f3f7ffce9,0x3fe0fbf2f7f3f7ffce6,0x3ff0fbf2f7f3f7ffcc6,2,2,0x3fe0fbf2fff3f7ffcc6,2,2,0x1dc45572d7f3f7ffd4a,2,
      0x3dd45572d7f3f7ffd0a,2,0x3df55572d7f3f7ffd08,0x3dff5572d7f3f7ffcc8,2,0x3fffd572d7f3f7ffcc6,0,0x3fffd772d7f3f7ffca6,2,0x3df75573d7f3f7ffcc8,0x3ff7d573d7f3f7ffcc6,0x3fffd573d7f3f7ffca6,
      2,0x3ff7d773d7f3f7ffca6,2,0,2,0x1dc45d76d7f3f7ffd0a,2,0x1dc45d7ed7f3f7ffd09,0x1dcc5d7ed7f3f7ffce9,0x1decdd7ed7fbf7ffce6,2,0x1deedd7ed7fbf7ffcc6,
      2,0x1decdd7edffff7ffca6,0,2,0x5c5d172d7f3f7ffd4b,0x5cfd172d7f3f7ffd0b,0x7efd172d7f3f7ffd09,0x27ffd172d7f3f7ffcc9,2,2,0x27efd372d7f3f7ffcc9,2,
      0x27eff3f2d7f3f7ffcc7,0x27effbf2d7f3f7ffca7,2,0x27effbf2d7f3f7ffca7,2,0xdefd17ad7fbf7ffd07,0x2dffd17ad7fbf7ffcc7,2,2,2,0xdefd97ed7fbf7ffcc7,2,
      2,0xdefd17adffff7ffcc7,0,2,0x5d7d173d7f3f7ffceb,0x7f7d173d7f3f7ffce9,2,2,0x15f7d173d7f3f7ffce9,2,0x35f7d173d7f3f7ffcc9,2,
      0,2,0x5c055f2d7f3f7ffd4c,0x5c05ff2d7f3f7ffd0c,0x7c07ff2d7f3f7ffd0a,0x27c07ff2d7f3f7ffcea,0x3fe07ff2f7f3f7ffce6,0x3ff07ff2f7f3f7ffcc6,2,0x3fe87ff2fff3f7ffca6,2,2,
      2,0x3fe07ff2fff3f7ffcc6,2,0x27c27ff2d7f3f7ffcca,0x3fe27ff2f7f3f7ffcc6,0x3ff27ff2f7f3f7ffca6,2,2,2,0x3fe27ff2fff3f7ffca6,2,0x27e3fff2d7f3f7ffcc7,
      2,0x27ebfff2d7f3f7ffca7,2,2,0xdc07ffad7f3ffffd08,0x2dc07ffad7f3ffffce8,2,0xdc87ffed7f3ffffcc8,0xdcc7ffed7f3ffffcc7,2,2,2,
      0xdc07ffadff3ffffce8,0xdc07ffafffbffffce6,0x2dc07ffafffbffffcc6,2,0xdc87ffaffffffffca6,0xdcc7ffaffffffffca5,2,2,0x5c05df6d7f3f7ffd0c,0xdc07dfed7f3ffffd08,0x2dc07ffed7f3ffffcc8,0x2fc07ffed7f3ffffcc7,
      0x2fc27ffed7f3ffffca7,2,2,0xdc87dfed7f3ffffce8,2,2,0xdc07dfedff3ffffce8,0xdc07dfefffbffffce6,0x2dc07dfefffbffffcc6,2,0xdc87dfeffffffffca6,0xdcc7dfeffffffffca5,
      0xddc7dfeffffffffc85,2,2,0x5c45dfed7f3f7ffd0a,0x5cc5dfed7f3f7ffcea,0xdecddfed7fbf7ffce6,2,0xdeeddfed7fbf7ffcc6,2,0x2decddfedffbf7ffca6,2,2,
      0xdecddfedffff7ffca6,0,2,2
    ] = some [] := by decide +kernel

private theorem chunk_4 :
    checkFlat 19 18 false 0x40044cb4dcfdfff 14 17 5 [
      0x1011132d373f7ffdd0,0x1135133d373f7ffd50,0x333d133d373f7ffd4d,0x3bbd133d373f7ffd0d,0xbbfd13bd37bf7ffd09,2,2,0xbbfd93fd37bf7ffcc9,0xbbfdd3fd37bf7ffcc8,2,2,0xbbfd13bdb7ff7ffcc9,
      0xbbfd13bdf7ff7ffcc8,0xfbfd13bdf7ff7ffca8,0x1fffd53bdf7ff7ffca5,0x3fffd53bdf7ff7ffc85,2,0x1fffd57bdf7ff7ffc85,0x1fffd5fbdf7ff7ffc84,2,2,2,0xbfbd1b3d3f3f7ffd09,0xffbd1f3d3f3f7ffcc9,
      2,0xffbd5f3d3f3f7ffcc8,2,2,2,0xbfbd1b3dbf3f7ffce9,2,0x233bd133d373f7ffd0d,0x2b3fd13bd37bf7ffd09,2,2,0x2b3fd93fd37bf7ffcc9,
      0x2b3fdd3fd37bf7ffcc8,2,2,0x2b3fd13bdb7ff7ffcc9,0x2b3fd13bdf7ff7ffcc8,0x2f3fd13bdf7ff7ffca8,0x3f7fd53bdf7ff7ffca5,0,2,2,2,0x3b3bf133f373f7ffd09,
      0x3f3bf133f373f7ffce9,2,2,0x3b3bfb33f373f7ffcc9,2,0x3b3bfbb3f373f7ffcc8,2,0x3b3bf133fb73f7ffce9,2,0x23b3d333d373f7ffced,0x2bf3d3b3d3f3f7ffce9,2,
      2,2,0x2bf3d3b3dbf3f7ffcc9,2,0x3bb3f333f373f7ffce9,0x3fb3f333f373f7ffcc9,2,2,0x3bb3fb33f373f7ffcc9,2,0x3bb3f333fb73f7ffcc9,2,
      0x23b3f3b3d373f7ffceb,2,0x23b3fbb3d373f7ffccb,0x2bb3ffbbd373ffffcc7,2,2,2,0x2bb3ffbbdb73ffffca7,2,0x157d133d373f7ffd4d,0x1dfd133d373f7ffd0d,0x9ffd13bd37bf7ffd09,
      0x29ffd13bd37bf7ffce9,2,2,0x9ffd93fd37bf7ffcc9,0x9ffdd3fd37bf7ffcc8,2,2,0x9ffd13bdb7ff7ffcc9,0x9ffd13bdf7ff7ffcc8,0xdffd13bdf7ff7ffca8,0x1dffd53bdf7ff7ffca6,0x3dffd53bdf7ff7ffc86,
      2,2,2,0xbdfd1b3d3f3f7ffd09,0x2bdfd3b3d3f3f7ffcc9,2,0x2bdff3b3d3f3f7ffcc8,0x2bdffbb3d3f3f7ffca8,0x2bdfffbbd3f3ffffca5,2,2,0x2bdfffbbdbf3ffffc85,
      2,2,2,0xbdfd1b3dbf3f7ffce9,2,2,0x5d7d173d373f7ffced,0xfd7d1f3d3f3f7ffce9,2,2,2,0xfd7d1f3dbf3f7ffcc9,
      2,0x1dd7d573d773f7ffce9,2,0x3dd7d573d773f7ffcc9,2,2,2,0x5d7d5f3d373f7ffceb,2,2,0x11375133d373f7ffd4d,0x313f5133d373f7ffd0d,
      0x393fd13bd37bf7ffd09,0x39bfd13bd37bf7ffce9,2,2,0x393fd93fd37bf7ffcc9,0x393fdd3fd37bf7ffcc8,2,2,0x393fd13bdb7ff7ffcc9,0x393fd13bdf7ff7ffcc8,0x3d3fd13bdf7ff7ffca8,0x3d7fd53bdf7ff7ffca6,
      2,2,2,0x3b3f7133f373f7ffd09,2,0x3bbf7333f373f7ffcc9,2,0x3bbf73b3f373f7ffcc8,2,0x3b3f7b33f373f7ffcc9,2,0x3b3f7bb3f373f7ffcc8,
      2,0x3b3f7133fb73f7ffce9,2,2,0x35375133d373f7ffd0d,0x3f377133f373f7ffd09,2,0x3fb77333f373f7ffcc9,2,0x3fb773b3f373f7ffcc8,2,0x3f377b33f373f7ffcc9,
      2,0x3f377bb3f373f7ffcc8,2,0x3f377133fb73f7ffce9,2,0x3d775533d773f7ffd09,2,0x3df75573d773f7ffcc9,2,0x3df755f3d773f7ffcc8,2,2,
      0x3d775533df77f7ffcc9,2,0x3d775533df7ff7ffcc8,0x3d7f5533df7ff7ffca8,0x3d7fd53bdf7ff7ffca6,0x3dffd53bdf7ff7ffc86,2,2,0
    ] = some [] := by decide +kernel

private theorem chunk_5 :
    checkFlat 19 58 false 0x40044cb4dcfdfff 14 17 6 [
      0x13411132d373f7ffdcd,0x33c31332d373f7ffd4d,0x3bc393b2d3f3f7ffd49,2,0x3bcbd3b2d3f3f7ffd09,0x3bcfd3b2d3f3f7ffd08,2,2,0x3bc39bf2d3f3f7ffd09,0x3bc39ff2d3f3f7ffd08,0x3fc39ff6d3f3f7ffcc8,0x3fc79ffed3f3f7ffcc6,
      0x3fcf9ffed3f3f7ffca6,2,2,0x3fc79ff6d7f3f7ffcc6,2,2,2,0x3bc393b2dbf3f7ffd29,2,0x3be33332f373f7ffd49,2,0x3bfb3332f373f7ffd09,
      0x3bff3332f373f7ffd08,2,2,0x3be33b32f373f7ffd29,2,0x3be33332fb73f7ffd29,2,0x33e39332d373f7ffd4b,0x33ebd332d373f7ffd0b,0x33efd332d373f7ffd0a,2,0x3befd33ad37bf7ffd07,
      2,2,0x3befdb3ed37bf7ffcc7,0x3befdf3ed37bf7ffcc6,2,2,0x3befd33adb7ff7ffcc7,0x3befd33adf7ff7ffcc6,0x3fefd33adf7ff7ffca6,0x3fefd73adf7ff7ffca5,2,2,
      0x33fb9332d373f7ffd0b,0x33ff9332d373f7ffd0a,2,0x3bff933ad37bf7ffd07,2,2,0x3bff9b3ed37bf7ffcc7,0x3bff9f3ed37bf7ffcc6,2,2,0x3bff933adb7ff7ffcc7,0x3bff933adf7ff7ffcc6,
      0x3fff933adf7ff7ffca6,0x3fff973adf7ff7ffca5,2,2,0x33c333b2d373f7ffd4b,0x33c33bf2d373f7ffd0b,0x33c33ff2d373f7ffd0a,0x37c33ff6d373f7ffcca,0x37c73ffed373f7ffcc8,0x37cf3ffed373f7ffca8,2,2,
      0x3fc73ff6d773f7ffcc7,2,2,2,0x3bc33ffad373ffffd07,0x3fc33ffed373ffffcc7,0x3fc73ffed373ffffcc6,2,2,0x3bcb3ffed373ffffcc7,0x3bcf3ffed373ffffcc6,2,
      2,2,0x3bc33ffadb73ffffce7,2,0x33c33bb2d373f7ffd2b,0x3bc33fbad373ffffd27,0x3fc33ffed373ffffcc7,0,0x3fc73ffed373ffffcc6,2,2,0x3bcb3fbed373ffffce7,
      0x3bcf3fbed373ffffce6,2,2,0x3fcb3fbadb73ffffcc7,2,2,2,0x3bc33fbadb73ffffd07,2,0x17c15172d373f7ffd4d,0x1fc1d1f2d3f3f7ffd49,2,
      0x1fcbd1f2d3f3f7ffd09,0x1febd1f2d3f3f7ffd08,0x3ffbd1f2d3f3f7ffcc8,0x3fffd1f2d3f3f7ffcc7,2,0x3ffbf1f2f3f3f7ffcc6,2,0x3ffbf1f2fbf3f7ffca6,2,2,0x1fc1dbf2d3f3f7ffd09,0x1fc1fbf2d3f3f7ffd08,
      0x3fc1fbf2d3f3f7ffce8,0x3fe1fbf2f3f3f7ffce6,2,0x3fe1fbf2fbf3f7ffcc6,2,2,0x1fc1d1f2dbf3f7ffd29,2,0x1fc55572d773f7ffd49,2,2,0x1fc55d76d773f7ffd09,
      2,0x1fc55d7ed773f7ffd08,0x1fcd5d7ed773f7ffce8,2,0x1fc55572df77f7ffd09,2,0x1fc55572df7ff7ffd08,0x1fcd5572df7ff7ffce8,2,0x17c5d172d373f7ffd4b,0x17cfd172d373f7ffd0b,0x17efd172d373f7ffd0a,
      0x37ffd172d373f7ffcca,0,0x3ffff172f373f7ffcc7,2,2,0x3ffff172fb73f7ffca7,2,0x1fefd17ad37bf7ffd07,0x3fffd17ad37bf7ffcc7,0,2,2,
      0x1fefd97ed37bf7ffcc7,2,2,0x1fefd17adb7ff7ffcc7,2,2,2,0x17c155f2d373f7ffd4b,0x17c15ff2d373f7ffd0b,0x17c17ff2d373f7ffd0a,0x37c17ff2d373f7ffcea,0x3fe17ff2f373f7ffce7,
      0x3fe97ff2fb73f7ffca7,2,2,2,0x3fe17ff2fb73f7ffcc7,2,0x1fc17ffad373ffffd07,0x3fc17ffad373ffffce7,2,0x1fc97ffed373ffffcc7,0x1fcd7ffed373ffffcc6,2,
      2,2,0x1fc17ffadb73ffffce7,2,0x17c15df6d373f7ffd0b,0x1fc17dfed373ffffd07,0x3fc17ffed373ffffcc7,0,2,0x1fc97dfed373ffffce7,2,2,
      0x1fc17dfedb73ffffce7,2,0x17c55dfed373f7ffd09,0x17cd5dfed373f7ffce9,2,2,0x37511132d373f7ffd6d,0x3f713132f373f7ffd69,0x3ff93932fb73f7ffce9,2,2,2,
      2,0x3f7b3132f373f7ffd29,2,0x3f7bb132f373f7ffd28,0x3ffbf132f373f7ffce8,0x3ffff132f373f7ffce7,0x3ffff136f377f7ffca7,0x3ffff53ef377f7ffca5,0x3ffffd3ef377f7ffc85,2,2,0x3ffff136f77ff7ffca5,
      0x3ffff136ff7ff7ffc85,2,0x3ffff136ff7ff7ffc85,2,0x3ffbf1b2f3f3f7ffce6,2,0x3ffbf1b2fbf3f7ffcc6,2,0x3f713b32f373f7ffd29,2,0x3f713bb2f373f7ffd28,0x3ff13bf2f373f7ffce8,
      0x3ff13ff2f373f7ffce7,0x3ff13ff6f373f7ffcc7,0x3ff53ffef373f7ffcc5,0x3ffd3ffef373f7ffca5,2,2,0x3ff1bbf2f3f3f7ffce6,2,0x3ff1bbf2fbf3f7ffcc6,2,0x3f713132fb73f7ffd49,2,
      0x3f551532d773f7ffd69,0x3fdd1d32df73f7ffce9,2,2,2,2,0x3f5d5536d777f7ffce9,2,0x3f5dd536d777f7ffce8,2,0x3f5d553ed777f7ffce8,0x3f5d5d3ed777f7ffcc8,
      2,0x3f5d5536d77ff7ffce8,0x3f5d5536df7ff7ffcc8,2,0x3f551d76d773f7ffd09,2,0x3f551df6d773f7ffd08,0x3fd51ff6d773f7ffcc8,2,0x3fd59ff6d7f3f7ffcc6,2,0x3fd59ff6dff3f7ffca6,
      2,0x3f551d7ed773f7ffd08,0x3f5d1d7ed773f7ffce8,2,0x3f551532df77f7ffd29,2,0x3f551532df7ff7ffd28,0x3f5d1532df7ff7ffd08,2,0x37751132d373f7ffd6b,0x377f1132d373f7ffd2b,0x3f7f913ad37bf7ffd27,
      0x3fffd13ad37bf7ffce7,0,2,0x3fff993adb7bf7ffcc7,2,2,2,0x3f7f993ed37bf7ffce7,0x3f7f9d3ed37bf7ffce6,0x3f7f9d7ed37bf7ffcc6,0x3f7f9dfed37bf7ffcc5,0x3fff9ffed37bf7ffc85,
      2,0x3fff9ffed3fbf7ffc84,0x3fff9ffedbfbf7ffc64,2,2,0x3f7f913adb7ff7ffce7,2,2,0x377f9132d373f7ffd2a,0x37ffd132d373f7ffcea,0,0x3fffd1b2d3f3f7ffce7,
      0x3fffd9b2dbf3f7ffca7,2,2,2,0x3fffd1b2dbf3f7ffcc7,2,0x377d5136d377f7ffceb,0x3f7dd13ed37ff7ffce7,2,2,0x3f7dd93ed37ff7ffcc7,2,
      0x3f7dd13edb7ff7ffcc7,2,0x377dd136d377f7ffcea,2,0x377d553ed377f7ffce9,0x377d5d3ed377f7ffcc9,2,2,0x377d5136d77ff7ffce9,0x377d5136df7ff7ffcc9,2,0x377d5136df7ff7ffcc9,
      2,0x13535133d373f7ffd4d,0x1373d133d373f7ffd4b,0x13fbd133d373f7ffd0b,0x1bffd13bd37bf7ffd07,2,2,0x1bffd93fd37bf7ffcc7,0x1bffdd3fd37bf7ffcc6,2,2,0x1bffd13bdb7ff7ffcc7,
      0x1bffd13bdf7ff7ffcc6,0x1fffd13bdf7ff7ffca6,0x1fffd53bdf7ff7ffca5,2,2,0x1bfbd1b3d3f3f7ffd08,2,2,0x1bfbd1b3dbf3f7ffce8,2,0x337bd133d373f7ffd0b,0x3b7fd13bd37bf7ffd07,
      2,2,0x3b7fd93fd37bf7ffcc7,0x3b7fdd3fd37bf7ffcc6,2,2,0x3b7fd13bdb7ff7ffcc7,0x3b7fd13bdf7ff7ffcc6,0x3f7fd13bdf7ff7ffca6,0x3f7fd53bdf7ff7ffca5,2,2,
      0x3b7bf133f373f7ffd08,2,0x3b7bfb33f373f7ffcc8,2,0x3b7bfbb3f373f7ffcc7,2,0x3b7bf133fb73f7ffce8,2,0x1357d133d373f7ffd4b,0x13dfd133d373f7ffd0b,0x1bffd13bd37bf7ffd07,0x3bffd13bd37bf7ffce7,
      2,2,0x1bffd93fd37bf7ffcc7,0x1bffdd3fd37bf7ffcc6,2,2,0x1bffd13bdb7ff7ffcc7,0x1bffd13bdf7ff7ffcc6,0x1fffd13bdf7ff7ffca6,0x1fffd53bdf7ff7ffca5,2,2,
      0x1bdfd1b3d3f3f7ffd08,2,2,0x1bdfd1b3dbf3f7ffce8,2,2,0x13775133d373f7ffd4b,0x337f5133d373f7ffd0b,0x3b7fd13bd37bf7ffd07,0x3bffd13bd37bf7ffce7,2,2,
      0x3b7fd93fd37bf7ffcc7,0x3b7fdd3fd37bf7ffcc6,2,2,0x3b7fd13bdb7ff7ffcc7,0x3b7fd13bdf7ff7ffcc6,0x3f7fd13bdf7ff7ffca6,0x3f7fd53bdf7ff7ffca5,2,2,0x3b7f7133f373f7ffd08,2,
      0x3b7f7b33f373f7ffcc8,2,0x3b7f7bb3f373f7ffcc7,2,0x3b7f7133fb73f7ffce8,2,2,0
    ] = some [] := by decide +kernel

private theorem chunk_6 :
    checkFlat 20 31 true 0x400040cbd4cbdfff 18 15 5 [
      0x30001032ff32f7ffdef,0x38001032ffbaffffdeb,0x38801032fffaffffdab,0x38c01032fffaffffdaa,0x3dc05072fffaffffd2a,0x3fc15172fffaffffd27,0x3fc35372fffaffffce7,2,2,2,0x3fc15373fffaffffce7,2,
      0,0x3dc45472fffaffffd28,2,0x3dc45c76fffaffffce8,2,0x3dc45c7efffaffffce7,0x3dcc5c7efffaffffcc7,0x3decdc7efffaffffcc5,0x3dfedc7efffaffffc85,0x3dffdc7efffaffffc84,2,2,
      0x3deedc7efffaffffca5,2,0x3dc5d072fffaffffd27,0x3dcfd072fffaffffce7,2,2,2,2,0x3dc055f2fffaffffd27,0x3dc05ff2fffaffffce7,2,2,
      0x3dc057f3fffaffffce7,2,0x3dc157f3fffaffffce6,2,0x3dc05df6fffaffffce7,2,2,2,0x38081032ffbeffffdab,0x380c1032ffbeffffdaa,0x3c1c5036ffbeffffd2a,0x3c3d5036ffbeffffd28,
      0x3c3f5036ffbeffffd08,0x3e3fd036ffbeffffd06,0x3ebfd036ffbeffffce6,2,0x3fbfd236ffbeffffca6,2,2,2,2,0x3c5dd036ffbeffffd27,0x3cdfd036ffbeffffce7,2,
      2,2,2,0x3c5c5436ffbeffffd28,2,0x3c5c5c76ffbeffffce8,2,0x3c5c5df6ffbeffffce6,0x3cdc5ff6ffbeffffca6,2,2,2,
      0x3c1c543effbeffffd28,0x3c1c5c3effbeffffd08,0x3c1c7cbeffbeffffd06,0x3c1c7ebeffbeffffce6,2,0x3c9c7efeffbeffffca6,2,2,2,0x3c1c5c7effbeffffce8,0x3c1c7cfeffbeffffce6,0x3c1c7efeffbeffffcc6,
      2,0x3c9c7efeffbeffffca6,2,2,2,2,0x38001832ffbaffffdcb,2,0x3c881832ffbaffffd6b,0x3ccc1c32ffbaffffd68,0x3dcc5c72fffaffffce8,2,
      2,2,0,0x3cdc5c36ffbeffffce8,2,2,2,0,0x3ccc1c76ffbaffffd28,2,2,2,
      2,2,0x32001032ffb2f7ffded,0x32801032fff2f7ffdad,0x32c01032fff2f7ffdac,0x37c05072fff2f7ffd2c,0x37c15172fff2f7ffd2a,2,0x37c15373fff2f7ffcea,0x37c173f3fff2f7ffce8,0x37c17bf3fff2f7ffcc8,2,
      0x37c17bf3fff2f7ffcc8,2,0,0x3fc45472fff2f7ffd29,0x3fcc5c72fff2f7ffce9,2,2,2,0x3fc45c76fff2f7ffce9,2,0x3fc45c7efff2f7ffce8,0x3fcc5c7efff2f7ffcc8,
      0x3fecdc7efffaf7ffcc5,0x3ffedc7efffaf7ffc85,0x3fffdc7efffaf7ffc84,2,0x3fffdc7efffaf7ffc84,2,0x3feedc7efffaf7ffca5,0x3fefdc7efffaf7ffca4,2,2,0x37c5d072fff2f7ffd29,0x37cfd072fff2f7ffce9,
      0x37efd072fff2f7ffce8,2,2,2,2,0x37c055f2fff2f7ffd29,0x37c05ff2fff2f7ffce9,2,2,0x37c057f3fff2f7ffce9,0x37c077f3fff2f7ffce8,0x37c07ff3fff2f7ffcc8,
      0x3fc07ffbfff2ffffcc5,0x3fc87ffffff2ffffc85,0x3fcc7ffffff2ffffc84,2,2,0x3fc87ffbfff2ffffca5,2,0,0x37c157f3fff2f7ffce8,2,0x37c05df6fff2f7ffce9,2,
      0x37c45dfefff2f7ffce7,0x37cc5dfefff2f7ffcc7,2,2,0x3ac090b2fff2f7ffda9,0x3fc0d0f2fff2f7ffd29,0x3fc1d1f2fff2f7ffd27,2,0x3fc1d3f3fff2f7ffce7,0x3fc1f3f3fff2f7ffce6,0x3fc1fbf3fff2f7ffcc6,2,
      0,0x3fc4d4f2fff2f7ffd27,2,0x3fc4dcf6fff2f7ffce7,2,0x3fc4dcfefff2f7ffce6,0x3fccdcfefff2f7ffcc6,2,0x3fc5d0f2fff2f7ffd27,2,2,0x3fc0d5f2fff2f7ffd27,
      0x3fc0d7f3fff2f7ffce7,0x3fc0f7f3fff2f7ffce6,0x3fc0fff3fff2f7ffcc6,2,0x3fc1d7f3fff2f7ffce6,2,0x3fc0ddf6fff2f7ffce7,2,2,0x3ec898b2fff2f7ffd49,0x3ecc9cb2fff2f7ffd47,0x3edcdcb6fff6f7ffcc7,
      2,0x3edddcb6fff6f7ffcc6,2,2,2,0x3ecc9cf6fff2f7ffd07,0x3ecc9df6fff2f7ffd06,0x3fcc9ff7fff2f7ffca6,2,0x3fcd9ff7fff2f7ffca5,2,0x3fcd9ff7fff2f7ffca5,
      2,2,2,2,0x3acad0b2fff2f7ffd49,0x3acfd0b2fff2f7ffd47,0x3bdfd0b3fff3f7ffcc7,2,0x3bdfd1b3fff3f7ffcc6,2,0x3bdfd1b3fff3f7ffcc6,2,
      0,0x3edfd0b6fff6f7ffcc7,2,0x3edfd4b6fff6f7ffcc6,2,2,2,0x3aebd0b2fff2f7ffd47,0x3bfbd0b3fff3f7ffcc7,0x3bffd0b3fff3f7ffcc6,2,0x3bfbd1b3fff3f7ffcc6,
      2,0x3bfbd1b3fff3f7ffcc6,2,0,0x3afbd0b2fff2f7ffd27,0x3affd0b2fff2f7ffd26,0x3effd0b6fff6f7ffcc6,0x3effd4b6fff6f7ffcc5,0x3effdcf6fff6f7ffc85,2,0x3effddf6fff6f7ffc84,2,
      2,2,2,0x3ac09af2fff2f7ffd49,0x3ac09ff2fff2f7ffd47,0x3bc09ff3fff2f7ffd07,0x3bc19ff3fff2f7ffd06,2,0x3bc19ff3fff2f7ffd06,2,0x3ec09ff6fff2f7ffd07,2,
      0x3ec49ff6fff2f7ffd06,2,0x3ac0bbf2fff2f7ffd47,0x3bc0bbf3fff2f7ffd07,0x3bc1bbf3fff2f7ffd06,2,0x3bc1bbf3fff2f7ffd06,2,0,2,0x33821232ffb2f7ffd6d,0x33c31332ffb2f7ffd6a,
      0x37c35372fff2f7ffcea,0x3fc75772fff2f7ffce7,2,2,2,0x37c7d372fff2f7ffce8,0x37cfd372fff2f7ffcc8,2,2,0x37c357f2fff2f7ffce8,0x37c35ff2fff2f7ffcc8,2,
      2,0,0x33d35333ffb3f7ffcea,0x33d7d333ffb3f7ffce8,0x33dfd333ffb3f7ffcc8,2,2,0x33f75333ffb3f7ffce8,0x33ff5333ffb3f7ffcc8,2,2,0,
      0,0x33c31373ffb2f7ffd2a,0x33c317f3ffb2f7ffd28,0x33c31ff3ffb2f7ffd08,2,0x37c31ff7ffb2f7ffcc8,2,0x37c71fffffb2f7ffcc6,0x37cf1fffffb2f7ffca6,2,2,0x3fc71ff7ffb2f7ffcc6,
      0x3fcf1ff7ffb2f7ffca6,2,2,0,0x3bc292b2ffb2f7ffd69,0x3fc2d2f2fff2f7ffce9,0x3fc6d6f2fff2f7ffce7,2,2,0x3fc7d2f2fff2f7ffce7,2,2,
      0x3fc2d7f2fff2f7ffce7,0x3fc2d7f3fff2f7ffcc7,0x3fc3d7f3fff2f7ffcc6,2,2,0,0x3fca9ab2ffb2f7ffd09,0x3fce9eb2ffb2f7ffd07,2,0x3fce9ef6ffb2f7ffcc7,0x3fce9ff6ffb2f7ffcc6,0x3fce9ff7ffb2f7ffca6,
      0x3fcf9ff7ffb2f7ffca5,2,2,2,2,0x3bcad2b2ffb2f7ffd29,0x3bcfd2b2ffb2f7ffd27,0x3bdfd2b3ffb3f7ffcc7,2,0x3bdfd3b3ffb3f7ffcc6,0x3bdfd3f3ffb3f7ffca6,0x3bdfd7f3ffb3f7ffca5,
      2,0,2,2,0x3bc29af2ffb2f7ffd29,0x3bc29ff2ffb2f7ffd27,0x3bc29ff3ffb2f7ffd07,0x3bc39ff3ffb2f7ffd06,0x3bd3dff3ffb3f7ffca6,0x3bd7dff3ffb3f7ffca5,2,2,
      0,0x3fc29ff6ffb2f7ffce7,2,0x3fc69ff6ffb2f7ffce6,2,2,0x33a39232ffb2f7ffd6a,0x33b3d233ffb3f7ffcea,0x33f7d233ffb3f7ffce8,2,2,0x33b7d233ffb3f7ffce9,
      2,0x33b3d333ffb3f7ffce9,0x33b3d373ffb3f7ffcc9,0x33f3d7f3ffb3f7ffcc6,0x33f3dff3ffb3f7ffca6,2,2,2,0,0x33abd232ffb2f7ffd2a,0x33efd232ffb2f7ffd28,2,
      0x37efd272fff2f7ffcc8,0x3fefd672fff2f7ffcc6,0x3fefde72fff2f7ffca6,2,2,2,0,2,0x33bb9232ffb2f7ffd2a,0x33bf9232ffb2f7ffd29,2,2,
      0x338233b2ffb2f7ffd6a,0x338233f3ffb2f7ffd2a,0x33c237f3ffb2f7ffd28,0x37c23ff7ffb2f7ffcc8,2,0x37c63fffffb2f7ffcc6,0x37ce3fffffb2f7ffca6,2,2,0x3fc63ff7ffb2f7ffcc6,0x3fce3ff7ffb2f7ffca6,2,
      2,0x37c277f3fff2f7ffcc8,0x3fc677f3fff2f7ffcc6,2,2,2,0,0x338333f3ffb2f7ffd29,0x339373f3ffb3f7ffcc9,0x33d7f3f3ffb3f7ffcc6,0x33dff3f3ffb3f7ffca6,2,
      2,2,0x33b773f3ffb3f7ffcc7,0x33bf73f3ffb3f7ffca7,2,2,0,0x33823bf2ffb2f7ffd2a,0x33c23ff2ffb2f7ffd28,0x37c23ff6ffb2f7ffce8,0x37c63ffeffb2f7ffce6,0x37ce3ffeffb2f7ffcc6,
      2,2,0x3fc63ff6ffb2f7ffce6,0x3fce3ff6ffb2f7ffcc6,2,2,0x37c27ff2fff2f7ffcc8,0x3fc67ff2fff2f7ffcc6,0x3fce7ff2fff2f7ffca6,2,2,2,
      0,2,0x33823bb2ffb2f7ffd4a,2,0x3a203032ff32f7ffdeb,0x3ea83832ff32f7ffd6b,0x3eec3c32ff32f7ffd68,0x3fec7c72ff72f7ffce8,2,2,2,2,
      0x3efc7c36ff36f7ffce8,0x3efd7c36ff36f7ffce7,2,2,2,2,0x3eec3c76ff32f7ffd28,2,2,2,2,2,
      0x3ba23232ff32f7ffd6b,0x3be33332ff32f7ffd68,0x3fe37372ff72f7ffce8,2,2,2,2,0x3bf37333ff33f7ffce8,2,0x3bf77333ff33f7ffce7,2,0,
      0,0x3be33373ff32f7ffd28,2,0,2,0x3ba3b232ff32f7ffd69,0x3bb3f233ff33f7ffce9,0x3bf7f233ff33f7ffce7,2,2,0x3bb7f233ff33f7ffce8,2,
      0x3bb3f333ff33f7ffce8,0x3bb3f373ff33f7ffcc8,2,0,0x3babf232ff32f7ffd29,0x3beff232ff32f7ffd27,2,0x3feff272ff72f7ffcc7,0x3feff672ff72f7ffcc6,2,2,2,
      2,0x3ba233b2ff32f7ffd69,0x3ba233f3ff32f7ffd29,0x3be237f3ff32f7ffd27,0x3fe23ff7ff32f7ffcc7,2,2,0x3fe63ff7ff32f7ffcc6,2,0x3fe277f3ff72f7ffcc7,0x3fe677f3ff72f7ffcc6,2,
      2,2,0x3ba333f3ff32f7ffd28,0x3bb373f3ff33f7ffcc8,2,0x3bb773f3ff33f7ffcc7,2,0,0x3ba23bf2ff32f7ffd29,0x3be23ff2ff32f7ffd27,0x3fe23ff6ff32f7ffce7,2,
      0x3fe63ff6ff32f7ffce6,2,0x3fe27ff2ff72f7ffcc7,0x3fe67ff2ff72f7ffcc6,2,2,2,2,0x3a3a3032ff32f7ffd8b,0x3a3f3032ff32f7ffd89,0x3e3f7036ff36f7ffd09,0x3e7ff036ff36f7ffd07,
      0x3efff036ff36f7ffce7,2,2,0x3e7f7436ff36f7ffd07,2,0x3e7f7c76ff36f7ffcc7,2,2,0x3e3f743eff36f7ffd07,0x3e3f7c3eff36f7ffce7,2,0x3e3f7c7eff36f7ffcc7,
      2,2,2,0x3b3f7033ff33f7ffd09,0x3b7ff033ff33f7ffd07,0x3bfff033ff33f7ffce7,2,2,0x3b7f7133ff33f7ffd07,2,0x3b7f7373ff33f7ffcc7,0x3b7f73f3ff33f7ffcc6,
      2,2,0x3b3f7133ff33f7ffd08,0x3b3f7373ff33f7ffcc8,0x3b3f73f3ff33f7ffcc7,2,2,0,2,0x3a3bb032ff32f7ffd89,0x3b3bf033ff33f7ffd09,0x3b7ff033ff33f7ffd07,
      2,2,0x3b7bf133ff33f7ffd07,2,0x3b7bf373ff33f7ffcc7,0x3b7bf3f3ff33f7ffcc6,2,2,0x3b3bf133ff33f7ffd08,0x3b3bf373ff33f7ffcc8,0x3b3bf3f3ff33f7ffcc7,2,
      2,0,0x3abbf032ff32f7ffd49,0x3afff032ff32f7ffd47,0x3efff036ff36f7ffce7,0x3efff436ff36f7ffce6,0x3efffc76ff36f7ffca6,2,2,2,2,0x3ffff072ff72f7ffcc7,
      0x3ffff172ff72f7ffcc6,2,0x3ffff472ff72f7ffcc6,2,2,2,2,0x3a203a32ff32f7ffdab,2,0x3a203bb2ff32f7ffda9,0x3b203bf3ff32f7ffd49,0x3b603ff3ff32f7ffd47,
      0x3f603ff7ff32f7ffd07,2,0x3f643ff7ff32f7ffd06,2,0x3fe07ff3ff72f7ffcc7,2,0x3fe47ff3ff72f7ffcc6,2,2,2,0x3b213bf3ff32f7ffd48,0x3b337bf3ff33f7ffcc8,
      0x3b33fbf3ff33f7ffcc7,2,2,0x3b377bf3ff33f7ffcc7,2,0,0x3b613bf3ff32f7ffd47,0x3fe17bf3ff72f7ffcc7,2,2,2,2,
      0x3b737bf3ff33f7ffcc7,0x3b73fbf3ff33f7ffcc6,2,2,0x3b777bf3ff33f7ffcc6,2,0,0x3aa03bf2ff32f7ffd69,0x3ae03ff2ff32f7ffd67,0x3ee03ff6ff32f7ffd27,2,0x3ee43ff6ff32f7ffd26,
      0x3efc7ff6ff36f7ffca6,2,0x3efd7ff6ff36f7ffca5,2,2,2,0x3fe07ff2ff72f7ffce7,0x3fe17ff2ff72f7ffce6,2,0x3fe47ff2ff72f7ffce6,2,2,
      2,2
    ] = some [] := by decide +kernel

private theorem chunk_7 :
    checkFlat 20 28 true 0x400040cbd4cbdfff 18 15 5 [
      0x14001032fd76f7ffdcf,0x1c001032fdfeffffdcb,0x1c801032fffeffffd8b,0x1e801032fffeffffd8a,0x3f821232fffeffffd0a,0x3fc31332fffeffffd07,0x3fc35372fffeffffcc7,2,2,2,0x3fc31373fffeffffcc7,2,
      0,0x3fa23232fffeffffd08,0x3fba3232fffeffffcc8,0x3fbf3232fffeffffcc6,2,2,2,0x3fa23a32fffeffffce8,2,0x3fa39232fffeffffd07,2,0x3fabd232fffeffffcc7,
      2,2,0x3fbb9232fffeffffcc7,0x3fbf9232fffeffffcc6,2,2,0x3f8233b2fffeffffd07,0x3f8233f3fffeffffcc7,2,0x3f8333f3fffeffffcc6,2,0x3f823bf2fffeffffcc7,
      2,2,0x3f823bb2fffeffffce7,2,2,0x1c081032fdfeffffdab,2,0x1c001832fdfeffffdab,2,0x3c881832fdfeffffd4b,0x3ea83832fdfeffffd48,2,
      0x3eba3832fdfeffffd08,2,2,0x3ea83a32fdfeffffd28,2,2,2,2,0x14401032fdf6f7ffdcd,0x14c01032fff6f7ffd8d,0x16c01032fff6f7ffd8c,0x37c21232fff6f7ffd0c,
      0x37c31332fff6f7ffd0a,2,0x37c31373fff6f7ffcca,0x37c317f3fff6f7ffcc8,0x37c31ff3fff6f7ffca8,2,2,0,0x3fe23232fff6f7ffd09,0x3fea3a32fff6f7ffcc9,2,2,
      0x3ffa3232fff6f7ffcc9,0x3fff3232fff6f7ffcc7,2,2,2,0x3fe23a32fff6f7ffce9,2,0x37e39232fff6f7ffd09,2,0x37ebd232fff6f7ffcc9,0x37efd232fff6f7ffcc8,2,
      2,0x37fb9232fff6f7ffcc9,0x37ff9232fff6f7ffcc8,2,2,0x37c233b2fff6f7ffd09,0x37c233f3fff6f7ffcc9,0x37c237f3fff6f7ffcc8,2,0x37c333f3fff6f7ffcc8,2,0x37c23bf2fff6f7ffcc9,
      0x37c23ff2fff6f7ffcc8,0x37c23ff6fff6f7ffca8,0x37c63ffefff6f7ffca6,0x37ce3ffefff6f7ffc86,2,2,2,0x37c23bb2fff6f7ffce9,2,0x1ec090b2fff6f7ffd89,0x3fc292b2fff6f7ffd09,0x3fc393b2fff6f7ffd07,
      2,0x3fc393f3fff6f7ffcc7,0x3fc397f3fff6f7ffcc6,2,0,0x3fe2b2b2fff6f7ffd07,0x3ffab2b2fff6f7ffcc7,2,2,0x3fe2bab2fff6f7ffce7,2,0x3fe392b2fff6f7ffd07,
      2,0x3ffb92b2fff6f7ffcc7,0x3fff92b2fff6f7ffcc6,2,2,0x3fc2b3b2fff6f7ffd07,0x3fc2b3f3fff6f7ffcc7,0x3fc2b7f3fff6f7ffcc6,2,0x3fc3b3f3fff6f7ffcc6,2,0x3fc2bbb2fff6f7ffce7,
      2,0x3ec898b2fff6f7ffd29,0x3ee8b8b2fff6f7ffd27,0x3efab8b2fff6f7ffce7,2,0x3efbb8b2fff6f7ffce6,2,0x3ee8bab2fff6f7ffd07,0x3ee8bbb2fff6f7ffd06,0x3fe8bbf3fff6f7ffca6,0x3fe8bff3fff6f7ffca5,0x3fe8bff7fff6f7ffc85,
      2,0x3fe9bbf3fff6f7ffca5,2,0x3fe9bbf3fff6f7ffca5,2,2,2,0x1ecad0b2fff6f7ffd29,0x1ecfd0b2fff6f7ffd27,2,0x1edfd0b6fff6f7ffce7,0x1effd0b6fff6f7ffce6,
      0x3effd0b6fff6f7ffcc6,0x3efff0b6fff6f7ffcc5,0x3efffab6fff6f7ffc85,2,0x3efffbb6fff6f7ffc84,2,2,0x1eebd0b2fff6f7ffd27,2,0x3efbd0b2fff6f7ffce7,0x3effd0b2fff6f7ffce6,0x3effd0b6fff6f7ffcc6,
      2,0x3efbf0b2fff6f7ffce6,0x3efbfab2fff6f7ffca6,2,0x3efbfbb2fff6f7ffca5,2,2,0x1ec09af2fff6f7ffd29,0x1ec09ff2fff6f7ffd27,0x1fc09ff3fff6f7ffce7,0x1fc19ff3fff6f7ffce6,2,
      0x1fc19ff3fff6f7ffce6,2,0x1ec09ff6fff6f7ffd07,2,0x1ec0bbf2fff6f7ffd27,0x1fc0bbf3fff6f7ffce7,0x1fc1bbf3fff6f7ffce6,2,0x1fc1bbf3fff6f7ffce6,2,0x3ec0bbf2fff6f7ffd07,0x3ee0bbf2fff6f7ffd06,
      0x3efabbf2fff6f7ffca6,2,2,0x3efbbbf2fff6f7ffca5,2,2,0x15c05072fdf6f7ffd4d,0x1fc0d0f2fdf6f7ffd49,2,0x3fc8d8f2fdf6f7ffce9,0x3fe8f8f2fdf6f7ffce7,2,
      0x3fe8faf2fdf6f7ffcc7,0x3fe8fbf2fdf6f7ffcc6,0x3fe8fbf3fdf6f7ffca6,0x3fe9fbf3fdf6f7ffca5,2,2,2,0x1fcad0f2fdf6f7ffd09,0x1febd0f2fdf6f7ffd07,2,0x3ffbd0f2fdf6f7ffcc7,0x3fffd0f2fdf6f7ffcc6,
      0x3fffd0f6fdf6f7ffca6,2,0x3ffbf0f2fdf6f7ffcc6,2,2,0x1fc0daf2fdf6f7ffd09,0x1fc0fbf2fdf6f7ffd07,0x1fc0fbf3fdf6f7ffce7,0x1fc1fbf3fdf6f7ffce6,2,0x3fc0fbf2fdf6f7ffce7,0x3fe0fbf2fdf6f7ffce6,
      2,2,0x17c15172fdf6f7ffd4a,2,2,0x17c15373fdf6f7ffd0a,0x17c173f3fdf6f7ffd08,0x17c17bf3fdf6f7ffce8,2,0x37c17bf3fdf6f7ffcc8,2,0x3fe17bf3fdf6f7ffcc6,
      0x3fe97bf3fdf6f7ffca6,2,2,0,0x15c5d072fdf6f7ffd4a,0x15cfd072fdf6f7ffd0a,0x17efd072fdf6f7ffd08,0x37ffd072fdf6f7ffcc8,0,0x3ffff072fdf6f7ffcc6,0x3ffff872fdf6f7ffca6,2,
      2,2,2,2,0x15ddd076fdf6f7ffcea,2,0x15fdd076fdf6f7ffce9,2,0x15ddd47efdf6f7ffce8,0x15dddc7efdf6f7ffcc8,2,0x15dddc7efdf6f7ffcc8,
      2,0x15c055f2fdf6f7ffd4a,0x15c05ff2fdf6f7ffd0a,0x17c07ff2fdf6f7ffd08,0x37c07ff2fdf6f7ffce8,0x3fe07ff2fdf6f7ffce6,0x3fe87ff2fdf6f7ffcc6,2,2,2,2,0x15c057f3fdf6f7ffd0a,
      0x17c077f3fdf6f7ffd08,0x37c07ff3fdf6f7ffcc8,2,0x3fe07ff3fdf6f7ffcc6,0x3fe87ff3fdf6f7ffca6,2,2,2,0x15c157f3fdf6f7ffd09,2,0x15c05df6fdf6f7ffd0a,2,
      0x15c45dfefdf6f7ffd08,0x15cc5dfefdf6f7ffce8,2,0x15dc5dfefdf6f7ffcc8,2,0x15fd5dfefdf6f7ffcc6,2,2,0x14041032fd7ef7ffdcd,0x140c1032fd7ef7ffdad,0x1c2c903afd7ef7ffda9,0x3c3e903afd7ef7ffd49,
      0x3c3f903afd7ef7ffd48,0x3d3fd03bfd7ff7ffcc8,0x3d7fd03bfd7ff7ffcc7,2,2,0x3d3fd13bfd7ff7ffcc7,2,0,0x3e3f903afd7ef7ffd47,0x3f3fd03bfd7ff7ffcc7,0x3f7fd03bfd7ff7ffcc6,2,
      2,0x3f3fd13bfd7ff7ffcc6,2,0,0x3fbf923aff7ef7ffcc7,2,2,2,2,0x3e3eb03afd7ef7ffd47,0x3fbeb23aff7ef7ffcc7,2,
      2,2,2,0x3e3eba3afd7ef7ffd07,2,2,0x1caed03afd7ef7ffd49,0x1cefd03afd7ef7ffd47,0x1dffd03bfd7ff7ffcc7,0,2,0x1dffd13bfd7ff7ffcc6,
      2,0,0x1defd07afd7ef7ffd07,2,2,0x1eafd03afd7ef7ffd47,0x1fbfd03bfd7ff7ffcc7,0,2,0x1fbfd13bfd7ff7ffcc6,2,0,
      0x3fafd23aff7ef7ffcc7,2,0x3faff23aff7ef7ffcc6,0x3faffa3aff7ef7ffca6,2,2,2,2,0x3cac983afd7ef7ffd49,0x3eacb83afd7ef7ffd47,0x3faeba3aff7ef7ffcc7,2,
      0x3fafba3aff7ef7ffcc6,2,2,2,0x3eacba3afd7ef7ffd27,2,2,2,0x1c2c983efd7ef7ffd69,0x1c2c9c3efd7ef7ffd68,0x1c2c9c7efd7ef7ffd48,2,
      2,0x141c5036fd7ef7ffd4d,0x1c3cd03efd7ef7ffd49,0x3c3ed03efd7ef7ffd09,0x3e3fd03efd7ef7ffd07,2,2,0x3e3ef03efd7ef7ffd07,2,0x3e3efa3efd7ef7ffcc7,2,2,
      0x1cbed03efd7ef7ffd09,0x1ebfd03efd7ef7ffd07,2,2,2,0x3cbcd83efd7ef7ffce9,0x3ebcf83efd7ef7ffce7,2,0x3ebcfa3efd7ef7ffcc7,2,2,2,
      0x1c3cd83efd7ef7ffd29,2,0x143d5036fd7ef7ffd4b,0x343f5036fd7ef7ffd0b,0x363fd036fd7ef7ffd09,0x36bfd036fd7ef7ffce9,2,2,0x3e3f7036fd7ef7ffd08,0x3ebf7836fd7ef7ffcc8,2,2,
      2,0x3e3f7a36fd7ef7ffcc8,2,0x3e3f7bb6fd7ef7ffcc6,2,2,2,0x145dd036fd7ef7ffd4a,0x14dfd036fd7ef7ffd0a,0x16ffd036fd7ef7ffd08,0x36ffd036fd7ef7ffce8,0x3efff036fd7ef7ffce6,
      0x3efff836fd7ef7ffcc6,2,0x3efffa36fd7ef7ffca6,2,2,2,2,2,0x15ddd076fd7ef7ffcea,2,0x17ddd176fd7ef7ffce8,2,
      2,0x15ddd5f6fd7ef7ffce7,2,2,0x15ddddf6fd7ef7ffcc7,2,0x141c543efd7ef7ffd4b,0x141c5c3efd7ef7ffd2b,0x1c1c7cbefd7effffd27,0x3c1c7ebefd7effffce7,2,2,
      0x1c9c7efefd7effffcc7,2,2,2,0x3c9c7cbefd7effffce7,2,2,0,0x141c5c7efd7ef7ffd0b,0x1c1c7cfefd7effffd07,0x3c1c7efefd7effffcc7,2,
      2,0x1c9c7efefd7effffcc7,2,2,0x3c9c7cfefd7effffcc7,2,2,0,0x145c5dfefd7ef7ffd08,0x14dc5ffefd7ef7ffcc8,0x16dc7ffefd7ef7ffcc6,0x36dc7ffefd7ef7ffca6,
      2,2,2,2,0x15dc5dfefd7ef7ffcc8,2,0x17dd5dfefd7ef7ffcc6,2,2,0x1c441432fd76f7ffdcb,0x3ccc1c32fd76f7ffd4b,0x3eec3c32fd76f7ffd48,
      2,0x3efe3c32fd76f7ffd08,0x3eff3c32fd76f7ffd07,2,2,0x3eec3e32fd76f7ffd28,2,2,2,2,0x1dc45472fd76f7ffd4b,2,
      0x1fc55572fd76f7ffd48,2,2,0x1fc55773fd76f7ffd08,2,0,0x1dc5d472fd76f7ffd49,0x1dcfd472fd76f7ffd09,0x1fefd472fd76f7ffd07,0x3fffd472fd76f7ffcc7,0,0x3ffff472fd76f7ffcc6,
      2,2,2,2,0x1dc455f2fd76f7ffd49,0x1dc45ff2fd76f7ffd09,0x1fc47ff2fd76f7ffd07,0x3fc47ff2fd76f7ffce7,0x3fe47ff2fd76f7ffce6,2,2,2,
      0x1dc457f3fd76f7ffd09,0x1fc477f3fd76f7ffd07,0x3fc47ff3fd76f7ffcc7,2,0x3fe47ff3fd76f7ffcc6,2,2,0x1dc557f3fd76f7ffd08,2,0x1c5c5436fd76f7ffd4b,2,0x1c7d5436fd76f7ffd49,
      0x3c7f5436fd76f7ffd09,0x3e7fd436fd76f7ffd07,0x3effd436fd76f7ffce7,2,2,0x3e7f7436fd76f7ffd07,2,0x3e7f7e36fd76f7ffcc7,2,2,2,0x1c5dd436fd76f7ffd49,
      0x1cdfd436fd76f7ffd09,0x1effd436fd76f7ffd07,0x3effd436fd76f7ffce7,0x3efff436fd76f7ffce6,0x3efffe36fd76f7ffca6,2,2,2,2,2,0x1c5c543efd76f7ffd4a,0x1c5c5c3efd76f7ffd2a,
      0x1c5c7cbefd76ffffd27,0x3c5c7ebefd76ffffce7,2,2,0x1cdc7efefd76ffffcc7,0x1cdc7ffefd76ffffcc6,2,2,2,0,0x1c441c76fd76f7ffd6b,2,
      0x1c441df6fd76f7ffd69,0x1cc41ff6fd76f7ffd29,0x1ec43ff6fd76f7ffd27,0x3ec43ff6fd76f7ffd07,0x3ee43ff6fd76f7ffd06,0x3efe3ff6fd76f7ffca6,0x3eff3ff6fd76f7ffca5,2,2,2,2,2,
      0x1d441ff7fd76f7ffd09,0x1f443ff7fd76f7ffd07,0x3f443ff7fd76f7ffce7,0x3f643ff7fd76f7ffce6,2,2,0x1d451ff7fd76f7ffd08,2,0x1f451ff7fd76f7ffd07,2,2,0x1c441c7efd76f7ffd6a,
      0x1c4c1c7efd76f7ffd4a,0x1c6c9c7efd7ef7ffd47,0x3c7e9c7efd7ef7ffce7,0x3c7f9c7efd7ef7ffce6,2,2,2,0x1ceedc7efd7ef7ffce7,0x1cefdc7efd7ef7ffce6,2,2,2,
      0
    ] = some [] := by decide +kernel

private theorem chunk_8 :
    checkFlat 20 26 true 0x400040cbd4cbdfff 18 15 5 [
      0x11001032f773f7ffdcf,0x13001032f7f3f7ffdcd,0x13801032fff3f7ffd8d,0x1b801032fffbffffd8a,0x1b881032ffffffffd4a,0x1b8c1032ffffffffd49,0x1f9c5036ffffffffcc9,0x1fbd5036ffffffffcc7,2,2,0x1fddd036ffffffffcc6,0x1fdfd036ffffffffca6,
      0x1fffd036ffffffffca5,0x3fffd036ffffffffc85,0x3ffff036ffffffffc84,2,2,0x1fddd076ffffffffca6,2,0x1fdc5436ffffffffcc7,0x1fdc5476ffffffffca7,0x1fdc55f6ffffffffca5,2,2,
      2,0x1f9c543effffffffcc7,0x1f9c5c3effffffffca7,0x1f9c7cbeffffffffca5,2,2,2,2,0x1b801832fffbffffd6a,2,0x3f881832fffbffffd0a,0x3fcc1c32fffbffffd07,
      0x3fcc5c72fffbffffcc7,2,2,2,0x3fcc1c76fffbffffcc7,2,2,0x3fa83832fffbffffd08,0x3fba3832fffbffffcc8,0x3fbf3832fffbffffcc6,2,2,
      0x3fbbb832fffbffffcc6,2,0x3fbbf832fffbffffca6,2,0x3fa83a32fffbffffce8,0x3fa83bb2fffbffffce6,0x3fa83bf3fffbffffca6,2,0x3fa93bf3fffbffffca5,2,0x3fa83bf2fffbffffcc6,2,
      2,2,0x1bc090b2fff3f7ffd89,0x1fc0d0f2fff3f7ffd29,0x1fc4d4f2fff3f7ffd27,2,0x1fc4dcf6fff3f7ffce7,2,0x1fc4dcfefff3f7ffce6,0x1fccdcfefff3f7ffcc6,2,0x1fc5d0f2fff3f7ffd27,
      0x1fd7d0f3fff3f7ffcc7,0x1ff7d0f3fff3f7ffcc6,2,0x1ff7d0f3fff3f7ffcc6,2,0x1fd7d1f3fff3f7ffcc6,0x1fd7d3f3fff3f7ffca6,0x1fd7f3f3fff3f7ffca5,2,2,0x1fc0d5f2fff3f7ffd27,0x1fc0d7f3fff3f7ffce7,
      0x1fc0f7f3fff3f7ffce6,0x3fc0fff3fff3f7ffca6,2,0x3fe0fff3fff3f7ffca5,2,0x1fc1d7f3fff3f7ffce6,0x1fd3d7f3fff3f7ffca6,0x1ff3d7f3fff3f7ffca5,2,2,0x1fc0ddf6fff3f7ffce7,2,
      2,0x3fc898b2fff3f7ffd09,0x3fcc9cb2fff3f7ffd07,2,0x3fcc9cf6fff3f7ffcc7,0x3fcc9df6fff3f7ffcc6,2,2,0x3fe8b8b2fff3f7ffd07,0x3ffab8b2fff3f7ffcc7,2,0x3ffbb8b2fff3f7ffcc6,
      2,0x3fe8bab2fff3f7ffce7,0x3fe8bbb2fff3f7ffce6,0x3fe8bbf3fff3f7ffca6,0x3fe8bff3fff3f7ffca5,0x3fe8bff7fff3f7ffc85,2,0x3fe9bbf3fff3f7ffca5,2,2,2,0x1bcad0b2fff3f7ffd29,
      0x1bcfd0b2fff3f7ffd27,0x1bdfd0b3fff3f7ffce7,0x1bffd0b3fff3f7ffce6,0x3bffd0b3fff3f7ffcc6,0x3bfff0b3fff3f7ffcc5,0x3bfffab3fff3f7ffc85,2,0x3bfffbb3fff3f7ffc84,0x3bfffbf3fff3f7ffc64,0x3bfffff3fff3f7ffc63,2,0x1bdfd1b3fff3f7ffce6,
      0x1bdfd3f3fff3f7ffca6,0x1bdff3f3fff3f7ffca5,2,0x1bdfd7f3fff3f7ffca5,2,2,0x1bebd0b2fff3f7ffd27,0x1bfbd0b3fff3f7ffce7,0x1bffd0b3fff3f7ffce6,2,0x1bfbd1b3fff3f7ffce6,0x1bfbd3f3fff3f7ffca6,
      0x1bfbf3f3fff3f7ffca5,2,0x1bfbd7f3fff3f7ffca5,2,0x3bfbd0b2fff3f7ffce7,0x3bffd0b2fff3f7ffce6,2,0x3bfbf0b2fff3f7ffce6,0x3bfbfab2fff3f7ffca6,2,0x3bfbfbb2fff3f7ffca5,2,
      2,0x1bc09af2fff3f7ffd29,0x1bc09ff2fff3f7ffd27,0x1bc09ff3fff3f7ffd07,0x1bc19ff3fff3f7ffd06,0x1bd3dff3fff3f7ffca6,0x1bf3dff3fff3f7ffca5,2,0x1bd7dff3fff3f7ffca5,2,2,0x1fc09ff6fff3f7ffce7,
      2,0x1fc49ff6fff3f7ffce6,2,0x1bc0bbf2fff3f7ffd27,0x1bc0bbf3fff3f7ffd07,0x1bc1bbf3fff3f7ffd06,0x1bd3fbf3fff3f7ffca6,0x1bf3fbf3fff3f7ffca5,2,0x1bd7fbf3fff3f7ffca5,2,2,
      0x3bc0bbf2fff3f7ffd07,0x3be0bbf2fff3f7ffd06,0x3bfabbf2fff3f7ffca6,2,2,0x3bfbbbf2fff3f7ffca5,2,2,0x33821232f7f3f7ffd4d,0x3bc292b2f7f3f7ffd49,0x3fc2d2f2f7f3f7ffce9,0x3fc6d6f2f7f3f7ffce7,
      2,2,0x3fc7d2f2f7f3f7ffce7,2,2,0x3fc2d7f2f7f3f7ffce7,0x3fc2d7f3f7f3f7ffcc7,0x3fc3d7f3f7f3f7ffcc6,0x3fd3d7f3f7f3f7ffca6,2,2,2,
      0x3bcad2b2f7f3f7ffd09,0x3bcfd2b2f7f3f7ffd07,0x3bdfd2b3f7f3f7ffcc7,2,0x3bdfd3b3f7f3f7ffcc6,0x3bdfd3f3f7f3f7ffca6,0x3bdfd7f3f7f3f7ffca5,2,2,2,0x3bc29af2f7f3f7ffd09,0x3bc29ff2f7f3f7ffd07,
      0x3bc29ff3f7f3f7ffce7,0x3bc39ff3f7f3f7ffce6,0x3bd3dff3f7f3f7ffca6,0x3bd7dff3f7f3f7ffca5,2,2,0x3fc29ff6f7f3f7ffcc7,2,0x3fc69ff6f7f3f7ffcc6,2,2,0x3ba23232f7f3f7ffd4a,
      2,0x3bba3232f7f3f7ffd0a,0x3bbf3232f7f3f7ffd08,2,0x3bbf7233f7f3f7ffcc8,0x3bfff233f7f3f7ffcc6,0,2,0x3bbf7333f7f3f7ffcc7,0x3bbf7373f7f3f7ffca7,2,2,
      0x3ba23a32f7f3f7ffd2a,2,0x33a39232f7f3f7ffd4a,0x33b3d233f7f3f7ffcea,0x33f7d233f7f3f7ffce8,2,2,0x33b7d233f7f3f7ffce9,2,0x33b3d333f7f3f7ffce9,0x33b3d373f7f3f7ffcc9,0x33f3d7f3f7f3f7ffcc6,
      0x33f3dff3f7f3f7ffca6,2,2,0x37f3d7f3f7f3f7ffca6,2,0x33abd232f7f3f7ffd0a,0x33efd232f7f3f7ffd08,2,0x37efd272f7f3f7ffcc8,0x3fefd672f7f3f7ffcc6,2,2,
      2,2,0x33bb9232f7f3f7ffd0a,0x33bf9232f7f3f7ffd09,2,2,0x338233b2f7f3f7ffd4a,0x338233f3f7f3f7ffd0a,0x33c237f3f7f3f7ffd08,2,0x37c277f3f7f3f7ffcc8,0x3fc677f3f7f3f7ffcc6,
      2,2,2,0x338333f3f7f3f7ffd09,0x339373f3f7f3f7ffcc9,0x33d7f3f3f7f3f7ffcc6,0x33dff3f3f7f3f7ffca6,2,2,0x37d7f3f3f7f3f7ffca6,2,0x33b773f3f7f3f7ffcc7,
      0x33bf73f3f7f3f7ffca7,2,2,0x33823bf2f7f3f7ffd0a,0x33c23ff2f7f3f7ffd08,0x37c23ff6f7f3f7ffcc8,0x37c63ffef7f3f7ffcc6,0x37ce3ffef7f3f7ffca6,2,2,0x3fc63ff6f7f3f7ffcc6,2,
      2,0x37c27ff2f7f3f7ffcc8,0x3fc67ff2f7f3f7ffcc6,2,2,2,2,0x33823bb2f7f3f7ffd2a,2,0x11401032f7f3f7ffdcd,0x11c01032fff3f7ffd8d,0x19c01032fffbffffd8a,
      0x19c81032ffffffffd4a,0x19cc1032ffffffffd49,0x1ddc5036ffffffffcc9,0x1dfd5036ffffffffcc7,2,2,0x1dddd036ffffffffcc7,0x1ddfd036ffffffffca7,0x1fffd036ffffffffca5,0x3fffd036ffffffffc85,0x3ffff036ffffffffc84,2,
      2,2,0x1ddc5436ffffffffcc8,2,0x1ddc543effffffffcc7,0x1ddc5c3effffffffca7,0x1ddc7cbeffffffffca5,2,2,2,2,0x19c01832fffbffffd6a,
      2,0x3dc81832fffbffffd0a,0x3dcc1c32fffbffffd08,2,0x3dcc1c76fffbffffcc8,0x3dcc1df6fffbffffcc6,0x3dcc1ff6fffbffffca6,2,2,2,0x3fe83832fffbffffd07,0x3fea3a32fffbffffcc7,
      2,2,0x3ffa3832fffbffffcc7,2,2,0x3fe83a32fffbffffce7,2,2,2,0x1bc090b2fff3f7ffd89,0x3bc292b2fff3f7ffd29,0x3be2b2b2fff3f7ffd27,
      0x3bfab2b2fff3f7ffce7,2,2,0x3be2bab2fff3f7ffd07,2,0x3be392b2fff3f7ffd27,0x3bf3d2b3fff3f7ffcc7,0x3bf7d2b3fff3f7ffcc6,2,0x3bf7d2b3fff3f7ffcc6,2,0x3bf3d3b3fff3f7ffcc6,
      0x3bf3d3f3fff3f7ffca6,0x3bf3d7f3fff3f7ffca5,2,0x3bfb92b2fff3f7ffce7,0x3bff92b2fff3f7ffce6,2,2,0x3bc2b3b2fff3f7ffd27,0x3bc2b3f3fff3f7ffce7,0x3bc2b7f3fff3f7ffce6,2,0x3bc3b3f3fff3f7ffce6,
      0x3bd3f3f3fff3f7ffca6,0x3bd7f3f3fff3f7ffca5,2,2,0x3bc2bbb2fff3f7ffd07,2,0x3fc898b2fff3f7ffd09,0x3fcc9cb2fff3f7ffd07,2,0x3fcc9cf6fff3f7ffcc7,0x3fcc9df6fff3f7ffcc6,2,
      2,0x3fe8b8b2fff3f7ffd07,0x3ffab8b2fff3f7ffcc7,2,0x3ffbb8b2fff3f7ffcc6,2,0x3fe8bab2fff3f7ffce7,0x3fe8bbb2fff3f7ffce6,0x3fe8bbf3fff3f7ffca6,0x3fe8bff3fff3f7ffca5,0x3fe8bff7fff3f7ffc85,2,
      0x3fe9bbf3fff3f7ffca5,2,2,2,0x1bcad0b2fff3f7ffd29,0x1bcfd0b2fff3f7ffd27,0x1bdfd0b3fff3f7ffce7,0x1bffd0b3fff3f7ffce6,0x3bffd0b3fff3f7ffcc6,0x3bfff0b3fff3f7ffcc5,0x3bfffab3fff3f7ffc85,2,
      0x3bfffbb3fff3f7ffc84,0x3bfffbf3fff3f7ffc64,0x3bfffff3fff3f7ffc63,2,0x1bdfd1b3fff3f7ffce6,0x1bdfd3f3fff3f7ffca6,0x1bdff3f3fff3f7ffca5,2,0x1bdfd7f3fff3f7ffca5,2,2,0x1bebd0b2fff3f7ffd27,
      0x1bfbd0b3fff3f7ffce7,0x1bffd0b3fff3f7ffce6,2,0x1bfbd1b3fff3f7ffce6,0x1bfbd3f3fff3f7ffca6,0x1bfbf3f3fff3f7ffca5,2,0x1bfbd7f3fff3f7ffca5,2,0x3bfbd0b2fff3f7ffce7,0x3bffd0b2fff3f7ffce6,2,
      0x3bfbf0b2fff3f7ffce6,0x3bfbfab2fff3f7ffca6,2,0x3bfbfbb2fff3f7ffca5,2,2,0x1bc09af2fff3f7ffd29,0x1bc09ff2fff3f7ffd27,0x1bc09ff3fff3f7ffd07,0x1bc19ff3fff3f7ffd06,0x1bd3dff3fff3f7ffca6,0x1bf3dff3fff3f7ffca5,
      2,0x1bd7dff3fff3f7ffca5,2,2,0x1fc09ff6fff3f7ffce7,2,0x1fc49ff6fff3f7ffce6,2,0x1bc0bbf2fff3f7ffd27,0x1bc0bbf3fff3f7ffd07,0x1bc1bbf3fff3f7ffd06,0x1bd3fbf3fff3f7ffca6,
      0x1bf3fbf3fff3f7ffca5,2,0x1bd7fbf3fff3f7ffca5,2,2,0x3bc0bbf2fff3f7ffd07,0x3be0bbf2fff3f7ffd06,0x3bfabbf2fff3f7ffca6,2,2,0x3bfbbbf2fff3f7ffca5,2,
      2,0x15c05072f7f3f7ffd4d,0x1fc0d0f2f7f3f7ffd49,0x3fc2d2f2f7f3f7ffce9,0x3fe2f2f2f7f3f7ffce7,2,0x3fe2faf2f7f3f7ffcc7,2,0x3fe3d2f2f7f3f7ffce7,2,2,0x3fc2f3f2f7f3f7ffce7,
      0x3fc2f3f3f7f3f7ffcc7,0x3fc3f3f3f7f3f7ffcc6,0x3fd3f3f3f7f3f7ffca6,2,0x3fc2fbf2f7f3f7ffcc7,2,2,0x1fcad0f2f7f3f7ffd09,0x1febd0f2f7f3f7ffd07,0x1ffbd0f3f7f3f7ffcc7,0x1fffd0f3f7f3f7ffcc6,2,
      0x1ffbd1f3f7f3f7ffcc6,0x1ffbd3f3f7f3f7ffca6,0x1ffbf3f3f7f3f7ffca5,2,0x3ffbd0f2f7f3f7ffcc7,0x3fffd0f2f7f3f7ffcc6,2,0x3ffbf0f2f7f3f7ffcc6,2,2,0x1fc0daf2f7f3f7ffd09,0x1fc0fbf2f7f3f7ffd07,
      0x1fc0fbf3f7f3f7ffce7,0x1fc1fbf3f7f3f7ffce6,0x1fd3fbf3f7f3f7ffca6,0x1ff3fbf3f7f3f7ffca5,2,2,0x3fc0fbf2f7f3f7ffce7,0x3fe0fbf2f7f3f7ffce6,2,2,0x1dc45472f7f3f7ffd4a,2,
      2,0x1dc45c76f7f3f7ffd0a,2,0x1dc45c7ef7f3f7ffd09,0x1dcc5c7ef7f3f7ffce9,0x1decdc7ef7fbf7ffce6,2,0x1deedc7ef7fbf7ffcc6,2,0x1decdc7efffff7ffca6,0,2,
      0x15c5d072f7f3f7ffd4a,0x15cfd072f7f3f7ffd0a,0x17efd072f7f3f7ffd08,0x37ffd072f7f3f7ffcc8,0,0x3ffff072f7f3f7ffcc6,2,2,0x37efd272f7f3f7ffcc8,0x3feff272f7f3f7ffcc6,2,0x3feffa72f7f3f7ffca6,
      2,2,2,0x15d7d073f7f3f7ffcea,0x17f7d073f7f3f7ffce8,2,2,0x15f7d073f7f3f7ffce9,2,0x15d7d173f7f3f7ffce9,0x15d7d373f7f3f7ffcc9,0x17d7f3f3f7f3f7ffcc6,
      0x17d7fbf3f7f3f7ffca6,2,2,0x37d7f3f3f7f3f7ffca6,2,2,0x15c055f2f7f3f7ffd4a,0x15c05ff2f7f3f7ffd0a,0x17c07ff2f7f3f7ffd08,0x37c07ff2f7f3f7ffce8,0x3fe07ff2f7f3f7ffce6,0x3fe87ff2fff3f7ffca6,
      2,2,2,0x37c27ff2f7f3f7ffcc8,0x3fe27ff2f7f3f7ffcc6,2,2,2,2,0x15c057f3f7f3f7ffd0a,0x17c077f3f7f3f7ffd08,0x37c07ff3f7f3f7ffcc8,
      2,0x3fe07ff3f7f3f7ffcc6,2,2,0x37c277f3f7f3f7ffcc8,0x3fe277f3f7f3f7ffcc6,2,2,2,0x15c157f3f7f3f7ffd09,0x15d357f3f7f3f7ffcc9,0x17f3d7f3f7f3f7ffcc6,
      0x17fbd7f3f7f3f7ffca6,2,2,0x37f3d7f3f7f3f7ffca6,2,0x15f757f3f7f3f7ffcc7,2,2,0x15c05df6f7f3f7ffd0a,2,0x15c45dfef7f3f7ffd08,0x15cc5dfef7f3f7ffce8,
      2,2,0x11011032f773f7ffdce,0x11135033f773f7ffd4e,0x1333d033f773f7ffd4b,0x13bbd033f773f7ffd0b,0x1bbfd03bf77bf7ffd07,2,2,0x1bbfd83ff77bf7ffcc7,0x1bbfdc3ff77bf7ffcc6,2,
      2,0x1bbfd03bff7ff7ffcc7,0,2,0x1bfbd0b3f7f3f7ffd07,0x1ffbd0f3f7f3f7ffcc7,2,2,2,2,0x1bfbd0b3fff3f7ffce7,2,
      0x333bd033f773f7ffd0b,0x3b3fd03bf77bf7ffd07,2,2,0x3b3fd83ff77bf7ffcc7,0x3b3fdc3ff77bf7ffcc6,2,2,0x3b3fd03bff7ff7ffcc7,0,2,0x3b3bf033f773f7ffd09,
      2,0x3b3bfa33f773f7ffcc9,2,0x3b3bfbb3f773f7ffcc7,0x3b3bfbf3f773f7ffca7,0x3b7bfff3f773f7ffca5,2,2,2,0x33b3d233f773f7ffceb,0x3bf3d2b3f7f3f7ffce7,2,
      2,2,0x3bf3d2b3fff3f7ffcc7,2,0x3bb3f233f773f7ffce9,2,0x3bb3fa33f773f7ffcc9,2,0x33b3f3b3f773f7ffce8,0x33b3f3f3f773f7ffcc8,0x33f3f7f3f773f7ffcc6,2,
      0x37f3f7f3f773f7ffca6,2,2,0x33b3fbb3f773f7ffcc8,2,0x1157d033f773f7ffd4b,0x11dfd033f773f7ffd0b,0x19ffd03bf77bf7ffd07,0x39ffd03bf77bf7ffce7,2,2,0x19ffd83ff77bf7ffcc7,
      0x19ffdc3ff77bf7ffcc6,2,2,0x19ffd03bff7ff7ffcc7,0,2,0x1bdfd0b3f7f3f7ffd07,0x3bdfd2b3f7f3f7ffcc7,2,2,2,2,
      0x1bdfd0b3fff3f7ffce7,2,2,0x15d7d073f773f7ffceb,0x1fd7d0f3f7f3f7ffce7,2,2,2,0x1fd7d0f3fff3f7ffcc7,2,0x1dd7d473f773f7ffce9,2,
      2,0x15d7d5f3f773f7ffce8,2,0x15d7d7f3f773f7ffcc8,0x17d7f7f3f773f7ffcc6,2,0x37d7f7f3f773f7ffca6,2,2,0x11375033f773f7ffd4c,0x313f5033f773f7ffd0c,0x393fd03bf77bf7ffd08,
      0x39bfd03bf77bf7ffce8,2,2,0x393fd83ff77bf7ffcc8,0x393fdc3ff77bf7ffcc7,2,2,0x393fd03bff7ff7ffcc8,0,0x393fd03bffffffffcc6,0x39bfd03bffffffffca6,2,
      0x393fd83bffffffffca6,2,0x3b3f7033f773f7ffd09,2,0x3bbf7233f773f7ffcc9,2,0x3bbf73b3f773f7ffcc7,0x3bbf73f3f773f7ffca7,0x3bff77f3f773f7ffca5,2,2,2,
      0x3b3f7a33f773f7ffcc9,2,0x3b3f7bb3f773f7ffcc7,0x3b3f7bf3f773f7ffca7,0x3b7f7ff3f773f7ffca5,2,2,2,2,0x11135133f773f7ffd4d,0x11135373f773f7ffd0d,0x131373f3f773f7ffd0a,
      0x13937bf3f773f7ffcca,0x1b937ffbf773ffffcc6,2,2,2,0x1b937ffbff73ffffca6,2,0x1bd3fbf3f7f3f7ffcc6,0x1fd3fbf3f7f3f7ffca6,2,2,0x1bdbfbf3f7f3f7ffca6,
      2,0x1bd3fbf3fff3f7ffca6,2,0x33137bf3f773f7ffcca,0x3b137ffbf773ffffcc6,2,2,2,0x3b137ffbff73ffffca6,2,0x3b337bf3f773f7ffcc8,2,
      0x3b3b7bf3f773f7ffca8,2,0x339373f3f773f7ffcca,0x3bd3f3f3f7f3f7ffcc6,0x3fd3f3f3f7f3f7ffca6,2,2,0x3bdbf3f3f7f3f7ffca6,2,0x3bd3f3f3fff3f7ffca6,2,0x3bb373f3f773f7ffcc8,
      2,0x3bbb73f3f773f7ffca8,2,0x115357f3f773f7ffd0a,0x11d35ff3f773f7ffcca,0x19d37ffbf773ffffcc6,0x39d37ffbf773ffffca6,2,2,2,0x19d37ffbff73ffffca6,2,
      0x1bd3dff3f7f3f7ffcc6,0x3bd3dff3f7f3f7ffca6,2,2,0x1bdbdff3f7f3f7ffca6,2,0x1bd3dff3fff3f7ffca6,2,2,0x15d357f3f773f7ffcca,0x1fd3d7f3f7f3f7ffcc6,0x3fd3d7f3f7f3f7ffca6,
      2,2,0x1fdbd7f3f7f3f7ffca6,2,0x1fd3d7f3fff3f7ffca6,2,0x1dd757f3f773f7ffcc8,2,2,0x13411132f773f7ffdcb,0x33c31332f773f7ffd4b,2,
      0x3be33332f773f7ffd48,2,0x3bfb3332f773f7ffd08,0x3bff3332f773f7ffd07,2,2,0x3be33b32f773f7ffd28,2,0x33e39332f773f7ffd49,0x33ebd332f773f7ffd09,0x33efd332f773f7ffd08,2,
      2,0x33fb9332f773f7ffd09,0x33ff9332f773f7ffd08,2,2,0x33c333b2f773f7ffd49,0x33c33bf2f773f7ffd09,0x33c33ff2f773f7ffd08,0x37c33ff6f773f7ffcc8,0x37c73ffef773f7ffcc6,0x37cf3ffef773f7ffca6,2,
      2,0x3fc73ff6f773f7ffcc6,2,2,2,0x33c33bb2f773f7ffd29,2,0x17c15172f773f7ffd4b,2,0x1fc55572f773f7ffd48,2,2,
      0x1fc55d76f773f7ffd08,2,0x1fc55d7ef773f7ffd07,0x1fcd5d7ef773f7ffce7,2,0x17c5d172f773f7ffd49,0x17cfd172f773f7ffd09,0x17efd172f773f7ffd08,0x37ffd172f773f7ffcc8,0,0x3ffff172f773f7ffcc6,2,
      2,2,2,0x17c155f2f773f7ffd49,0x17c15ff2f773f7ffd09,0x17c17ff2f773f7ffd08,0x37c17ff2f773f7ffce8,0x3fe17ff2f773f7ffce6,0x3fe97ff2ff73f7ffca6,2,2,2,
      2,0x17c15df6f773f7ffd09,2,0x17c55dfef773f7ffd07,0x17cd5dfef773f7ffce7,2,2,0x13535133f773f7ffd4b,0x1373d133f773f7ffd49,0x13fbd133f773f7ffd09,2,2,
      0x337bd133f773f7ffd09,2,0x3b7bf133f773f7ffd07,2,0x3b7bfb33f773f7ffcc7,2,0x3b7bfbb3f773f7ffcc6,2,0x1357d133f773f7ffd49,0x13dfd133f773f7ffd09,2,2,
      2,0x13775133f773f7ffd49,0x337f5133f773f7ffd09,2,0x3b7f7133f773f7ffd07,2,0x3b7f7b33f773f7ffcc7,2,0x3b7f7bb3f773f7ffcc6,2,2,0,
      0x13411373f773f7ffd6b,0x134133f3f773f7ffd69,0x13c13bf3f773f7ffd29,2,2,0x33413bf3f773f7ffd29,2,0x3b613bf3f773f7ffd27,2,0x3b7b3bf3f773f7ffcc7,0x3b7f3bf3f773f7ffcc6,2,
      2,0x3b7bbbf3f773f7ffcc6,2,0x134117f3f773f7ffd69,0x13c11ff3f773f7ffd29,2,2,0x17411ff7f773f7ffd09,2,0x17451ffff773f7ffd07,0x174d1ffff773f7ffce7,2,
      2,0x1f451ff7f773f7ffd07,2,2,0
    ] = some [] := by decide +kernel

private theorem chunk_9 :
    checkFlat 20 62 true 0x400040cbd4cbdfff 18 15 6 [
      0x35101032f532f7ffdcf,0x3f303032f532f7ffdcb,0x3fb83832fd32f7ffd4b,2,2,2,0x3fb83832fdbaffffd48,0x3fb83832fffaffffd08,0x3ff83832fffaffffd07,0x3ff87872fffaffffcc7,2,2,
      0,0x3fb83832fdbeffffd28,0x3fbc3832fdbeffffd27,0x3fbc7836fdbeffffce7,2,2,0,0x3fb23232f732f7ffd4b,2,0x3fb3b232f732f7ffd49,0x3fb3f233f733f7ffce9,0x3ff7f233f733f7ffce7,
      2,2,0x3fb3f333f733f7ffce8,0x3fb3f373f733f7ffcc8,2,0,0x3fbbf232f732f7ffd09,0x3ffff232f732f7ffd07,0x3ffff236f736f7ffcc7,2,0x3ffff236f73ef7ffcc6,0x3ffff236ff3ef7ffca6,
      2,0x3ffff272f772f7ffcc7,2,0x3ffff272f7f2f7ffcc6,0x3ffff272fff2f7ffca6,2,2,0x3fb233b2f732f7ffd49,0x3fb233f3f732f7ffd09,0x3ff237f3f732f7ffd07,0x3ff23ff7f732f7ffcc7,2,
      2,0x3ff277f3f772f7ffcc7,2,0x3ff277f3f7f2f7ffcc6,0x3ff277f3fff2f7ffca6,2,0x3fb333f3f732f7ffd08,0x3fb373f3f733f7ffcc8,2,0,0x3fb23bf2f732f7ffd09,0x3ff23ff2f732f7ffd07,
      0x3ff23ff6f732f7ffce7,2,0x3ff27ff2f772f7ffcc7,2,0x3ff27ff2f7f2f7ffcc6,0x3ff27ff2fff2f7ffca6,2,2,0x3fb23232f7b2f7ffd4a,0x3fb23232fff2f7ffd0a,0x3ff23232fff2f7ffd09,0x3ff27272fff2f7ffcc9,
      0x3ff7f272fff2f7ffcc6,0x3ffff272fff2f7ffca6,2,2,2,0x3ff277f2fff2f7ffcc6,0x3ff27ff2fff2f7ffca6,2,0x3ff277f3fff2f7ffca6,0x3ff377f3fff2f7ffca5,2,2,
      0x3fb23232fffaffffd08,0x3fba3232fffeffffcc8,0x3fbe3232fffeffffcc7,2,2,0x3fb23a32fffaffffce8,2,0x3f3a3032f532f7ffd8b,2,0x3f3bb032f532f7ffd89,0x3f3bf033f533f7ffd29,0x3f7ff033f533f7ffd27,
      0x3f7ff037f537f7ffce7,2,0x3f7ff037f53ff7ffce6,0x3f7ff037fd3ff7ffcc6,2,0x3ffff073f573f7ffcc7,2,2,0x3ffff073f5f3f7ffcc6,2,0x3f3bf133f533f7ffd28,0x3f3bf373f533f7ffce8,
      0x3f3bf3f3f533f7ffce7,0x3fbbfbf3f533f7ffca7,2,0x3ffbfbf3f5b3f7ffca5,2,2,2,0,0x3fbbf032f532f7ffd49,0x3ffff032f532f7ffd47,0x3ffff036f536f7ffd07,2,
      0x3ffff036f53ef7ffd06,0x3ffff036fd3ef7ffce6,2,0x3ffff072f572f7ffd07,2,0x3ffff072f5f2f7ffd06,0x3ffff072fff2f7ffcc6,0,2,2,0x3f303a32f532f7ffd8b,2,
      0x3f303bb2f532f7ffd89,0x3f303bf3f532f7ffd49,0x3f703ff3f532f7ffd47,0x3f703ff7f532f7ffd27,2,0x3ff07ff3f572f7ffce7,2,2,0x3ff07ff3f5f2f7ffce6,0x3ff07ff3fff2f7ffca6,0,2,
      0x3f313bf3f532f7ffd48,0x3f337bf3f533f7ffce8,0x3f33fbf3f533f7ffce7,0x3fbbfbf3f533f7ffca7,2,0x3ffbfbf3f5b3f7ffca5,2,2,2,0,0x3fb03bf2f532f7ffd49,0x3ff03ff2f532f7ffd47,
      0x3ff03ff6f532f7ffd27,2,0x3ff07ff2f572f7ffd07,2,0x3ff07ff2f5f2f7ffd06,0x3ff07ff2fff2f7ffcc6,0,2,2,0x3d541432f532f7ffdcb,0x3ddc1c32fd32f7ffd4b,2,
      2,2,0x3ddc1c32fdbaffffd48,0x3ddc1c32fffaffffd08,0,0x3fdc1c32fffaffffd07,0x3fde1e32fffaffffcc7,2,2,2,0,0x3dd45472f572f7ffd4b,
      2,0x3dd5d472f572f7ffd49,0x3ddfd472f572f7ffd09,0x3fffd472f572f7ffd07,0,0x3fffd672f772f7ffcc7,2,0x3fffd672f7f2f7ffcc6,0x3fffd672fff2f7ffca6,2,2,0x3dd7d473f573f7ffce9,
      0x3ff7d473f573f7ffce7,0x3fffd473f573f7ffcc7,2,2,0x3dd7d573f573f7ffce8,0x3dd7d773f573f7ffcc8,2,0,0x3dd455f2f572f7ffd49,0x3dd45ff2f572f7ffd09,0x3fd47ff2f572f7ffd07,0,
      0x3fd67ff2f772f7ffcc7,2,0x3fd67ff2f7f2f7ffcc6,0x3fd67ff2fff2f7ffca6,2,2,0x3dd457f3f572f7ffd09,0x3fd477f3f572f7ffd07,0x3fd47ff3f572f7ffce7,2,0x3fd677f3f772f7ffcc7,2,
      0x3fd677f3f7f2f7ffcc6,0x3fd677f3fff2f7ffca6,2,0x3dd557f3f572f7ffd08,0x3dd757f3f573f7ffcc8,2,0,0x3dd45472f5f2f7ffd4a,0x3dd45472fff2f7ffd0a,0x3fd45472fff2f7ffd09,0x3fd65672fff2f7ffcc9,0x3ff7d672fff2f7ffcc6,
      2,0x3fffd672fff2f7ffca6,2,0x3fffd672fff2f7ffca6,2,0x3fd677f2fff2f7ffcc6,0x3fd677f3fff2f7ffca6,0x3fd777f3fff2f7ffca5,2,0x3fd67ff2fff2f7ffca6,2,0x3fd67ff2fff2f7ffca6,
      2,0x3dd45472fffaffffd08,0x3ddc5472fffeffffcc8,0,2,0x3dd45c72fffaffffce8,2,0x3d5c5436f536f7ffd4b,2,0x3d5dd436f536f7ffd49,0x3ddfd436f536f7ffd09,0x3fffd436f536f7ffd07,
      0,0x3fffd636f736f7ffcc7,2,0x3fffd636f7b6f7ffcc6,2,2,0x3d5fd437f537f7ffce9,0x3f7fd437f537f7ffce7,0,2,0x3d5fd537f537f7ffce8,2,
      0,0x3d5c543ef536f7ffd4a,0x3d5c5c3ef536f7ffd2a,0x3d5c7cbef536ffffd27,0x3d5c7ebef536ffffd07,2,0x3ddc7efef536ffffcc7,0x3ddc7ffef536ffffcc6,0x3ddc7ffff536ffffca6,0x3ddd7ffff536ffffca5,2,2,
      2,0x3d5c7cbefd36ffffd07,2,0x3d5c5436f53ef7ffd4a,0x3d5c5436fd3ef7ffd2a,0x3d5c5436fdbeffffd28,0x3ddc5436fffeffffcc8,0,0x3fdc5436fffeffffcc7,2,2,0x3d5c5c36fdbeffffd08,
      2,0x3d541c76f532f7ffd6b,2,0x3d541df6f532f7ffd69,0x3dd41ff6f532f7ffd29,0x3fd43ff6f532f7ffd27,0,0x3fd63ff6f732f7ffce7,2,0x3fd63ff6f7b2f7ffce6,0x3fd63ff6fff2f7ffca6,0,
      2,2,0x3d541ff7f532f7ffd29,0x3f543ff7f532f7ffd27,0,0x3fd63ff7f732f7ffcc7,2,2,0x3fd63ff7f7b2f7ffcc6,2,0x3d551ff7f532f7ffd28,0x3d575ff7f533f7ffcc8,
      2,0x3d57dff7f533f7ffcc7,2,0,0x3d541c7ef532f7ffd6a,0x3d5c1c7ef532f7ffd4a,0x3d7c9c7ef53af7ffd47,0x3d7e9c7ef53af7ffd27,2,0x3dfedc7ef53af7ffce7,0x3dffdc7ef53af7ffce6,0x3dffdc7ff53bf7ffca6,
      0x3dffdd7ff53bf7ffca5,0x3dffdf7ff53bf7ffc85,2,0,2,2,0x3d7c9c7efd3ef7ffd07,0,2,0x37511132f532f7ffdcb,0x37d31332f732f7ffd4b,2,
      0x37f39332f732f7ffd49,0x37fbd332f732f7ffd09,0x37ffd332f732f7ffd08,0x37ffd336f736f7ffcc8,0x37ffd73ef736f7ffcc6,0x37ffdf3ef736f7ffca6,2,2,0x37ffd336f73ef7ffcc7,0x37ffd336ff3ef7ffca7,2,2,
      0x37fb9332f732f7ffd29,2,0x37d333b2f732f7ffd49,0x37d33bf2f732f7ffd09,0x37d33ff2f732f7ffd08,0x37d33ff6f732f7ffce8,0x37d73ffef732f7ffce6,0x37df3ffef732f7ffcc6,2,2,2,0x37d33bb2f732f7ffd29,
      2,0x37d31332f7b2f7ffd4a,0x37d31332fff2f7ffd0a,0,0x3fd31332fffaffffd07,0x3fdb1332fffeffffcc7,0x3fdf1332fffeffffcc6,2,2,0x3fd31b32fffaffffce7,2,0x3fdb1b32fffaffffcc7,
      2,2,0x37d15172f572f7ffd4b,2,0x37d5d172f572f7ffd49,0x37dfd172f572f7ffd09,2,2,0x37ddd176f576f7ffce9,2,0x37ddd57ef576f7ffce7,0x37dddd7ef576f7ffcc7,
      2,0x37dddd7ef576f7ffcc7,2,0x37ddd176f57ef7ffce8,0x37ddd176fd7ef7ffcc8,2,0x37d155f2f572f7ffd49,0x37d15ff2f572f7ffd09,2,2,0x37d15df6f572f7ffd09,2,
      0x37d55dfef572f7ffd07,0x37dd5dfef572f7ffce7,2,0x37dd5dfef576f7ffcc7,2,0x37dd5dfef57ef7ffcc6,0x37dd5dfefd7ef7ffca6,2,0x37d15172f5f2f7ffd4a,0x37d15172fff2f7ffd0a,0,0x3fd15172fffaffffd07,
      0x3fd95172fffeffffcc7,0x3fdd5172fffeffffcc6,0x3fdd5176fffeffffca6,2,2,0x3fd15972fffaffffce7,2,0x3fd95972fffaffffcc7,2,2,0x37535133f533f7ffd4b,0x3773d133f533f7ffd49,
      0x37fbd133f533f7ffd09,2,2,0x377bd133f533f7ffd29,2,0x3757d133f533f7ffd49,0x37dfd133f533f7ffd09,2,2,0x375fd137f537f7ffce9,2,0x375fd53ff537f7ffce7,
      0x375fdd3ff537f7ffcc7,2,2,0x375fd137f53ff7ffce8,0x375fd137fd3ff7ffcc8,2,0,0,0x37511373f532f7ffd6b,0x375133f3f532f7ffd69,0x37d13bf3f532f7ffd29,2,
      2,0x37513bf3f532f7ffd49,2,0x375117f3f532f7ffd69,0x37d11ff3f532f7ffd29,2,2,0x37511ff7f532f7ffd29,2,0x37551ffff532f7ffd27,0x375d1ffff532f7ffd07,2,
      0x375d5ffff536f7ffcc7,2,0x375ddffff536f7ffcc6,2,0x375d5ffff53ef7ffcc6,0x375d5ffffd3ef7ffca6,2,0,0x35351032f532f7ffdcc,0x353f1032f532f7ffd8c,0x3d3f903af53af7ffd88,0x3dbfd03af53af7ffd48,
      0x3dffd03af53af7ffd47,0x3dffd07af57af7ffd07,2,0x3dffd07af5faf7ffd06,0x3dffd07afffaf7ffcc6,0x3fffd07afffaf7ffcc5,0x3fffd27afffaf7ffca5,2,0x3dffd07afffaffffcc5,0x3dffd87afffaffffca5,2,2,
      0x3dbf983afd3af7ffd28,2,2,2,0x3d3f983ef53af7ffd48,0x3d3f9c3ef53af7ffd47,0x3d3f9c7ef53af7ffd27,2,2,0x3d3f903afd3ef7ffd48,0,2,
      0x373f9032f532f7ffd8a,0x37bfd032f532f7ffd4a,0x37ffd032f532f7ffd49,0x37ffd072f572f7ffd09,0x37ffd5f2f572f7ffd06,0x37ffdff2f572f7ffcc6,2,2,0x37ffd7f3f572f7ffcc6,0x37fff7f3f572f7ffcc5,0x37fffff3f572f7ffca5,2,
      0,0x37ffddf6f572f7ffcc6,2,2,0x37ffd072f5f2f7ffd08,0x37ffd072fff2f7ffcc8,0,0x3fffd072fffaffffcc5,2,0x3fffd872fffaffffca5,2,0x3fffd872fffaffffca5,
      2,2,0x37bf9232f732f7ffd2a,2,0x37bfb3b2f732f7ffd27,0x37bfb3f3f732f7ffce7,2,0,0x37bfbbf2f732f7ffce7,2,2,0x37bfbbb2f732f7ffd07,
      2,0x37bf9232f7b2f7ffd29,0x37bf9232fff2f7ffce9,0x37ff9232fff2f7ffce8,0x37ffd272fff2f7ffca8,0,0x37ffd7f2fff2f7ffca5,0x37ffdff2fff2f7ffc85,2,2,2,0x3fbf9232fffaffffce6,
      2,0x3fbf9a32fffaffffcc6,2,0x3fbf9a32fffaffffcc6,2,0x353d5036f536f7ffd4c,0x3d3dd03ef53ef7ffd48,0x3dbfd03ef53ef7ffd08,0x3fbfd03ef53ef7ffd07,0x3fbfd23ef73ef7ffcc7,2,0x3fbfd23ef7bef7ffcc6,
      2,2,0x3dbdd83efd3ef7ffce8,2,2,2,0x3d3dd83ef53ef7ffd28,2,0x3d3dd03efd3ef7ffd28,2,0x357dd036f536f7ffd4a,0x35ffd036f536f7ffd0a,
      0x37ffd036f536f7ffd09,0x37ffd236f736f7ffcc9,0x37fff3b6f736f7ffcc6,2,2,0x37fffbb6f736f7ffca6,2,0x37ffd236f7b6f7ffcc8,2,2,0x35fdd076f576f7ffcea,2,
      0x35fdd5f6f576f7ffce7,2,2,0x35fdddf6f576f7ffcc7,2,0x35fdd076f5f6f7ffce9,2,0x353d543ef536f7ffd4a,0x353d5c3ef536f7ffd2a,2,0x353d5c7ef536f7ffd0a,2,
      0x357d5dfef536f7ffd07,0x35fd5ffef536f7ffcc7,2,2,0x357d5ffff536f7ffcc7,2,0,0x35fd5dfef576f7ffcc7,2,0x35fd5dfef5f6f7ffcc6,2,0x353d5036f53ef7ffd4b,
      0x353d5036fd3ef7ffd2b,0x3d3d5036fdbeffffd28,0x3dbd5036fffeffffcc8,0x3dfd5036fffeffffcc7,0x3dfd5076fffeffffca7,2,0x3fbd5036fffeffffcc7,2,2,0x3d3d5836fdbeffffd08,2,0x3dbd5836fdbeffffce8,
      2,2,0x35375033f533f7ffd4c,0x3737d033f533f7ffd4a,0x37bfd033f533f7ffd0a,0x3fbfd03bf53bf7ffd07,0x3fbfd83bfd3bf7ffcc7,2,2,0x3fbfd83ff53bf7ffcc7,0x3fbfdc3ff53bf7ffcc6,0x3fbfdc7ff53bf7ffca6,
      2,2,0x3fbfd03bfd3ff7ffcc7,0,2,2,0x37b7d233f733f7ffcea,2,0x37b7f3b3f733f7ffce7,0x37b7f3f3f733f7ffcc7,2,2,
      0x37b7fbb3f733f7ffcc7,2,0x37b7d233f7b3f7ffce9,2,0x3577d033f533f7ffd4a,0x35ffd033f533f7ffd0a,0x3dffd03bf53bf7ffd07,0x3dffd83bfd3bf7ffcc7,2,2,0x3dffd83ff53bf7ffcc7,0x3dffdc3ff53bf7ffcc6,
      0x3dffdc7ff53bf7ffca6,2,2,0x3dffd03bfd3ff7ffcc7,0,2,2,0x35f7d073f573f7ffcea,2,0x35f7d5f3f573f7ffce7,2,0x35f7d7f3f573f7ffcc7,
      2,2,0x35f7d073f5f3f7ffce9,2,0x35375133f533f7ffd4b,0x35375373f533f7ffd0b,0x373773f3f533f7ffd08,0x37b77bf3f533f7ffcc8,2,2,0x37377bf3f533f7ffce8,2,
      0x37b773f3f733f7ffcc8,2,0x37b773f3f7b3f7ffcc7,2,0x357757f3f533f7ffd08,0x35f75ff3f533f7ffcc8,2,2,0x35775ff7f533f7ffcc8,2,0x35775ffff533f7ffcc7,0x357f5ffff533f7ffca7,
      2,0x35f757f3f573f7ffcc8,2,0x35f757f3f5f3f7ffcc7,2,0
    ] = some [] := by decide +kernel

private theorem chunk_10 :
    checkFlat 19 29 false 0x1000d08bf19bffff 14 16 5 [
      0xc003422fceeffffdcd,0xc803422feeeffffd8d,0xe803422ffeeffffd8b,0xf803422ffefffffd4b,0xf813422ffffffffd49,0xf913422ffffffffd29,2,0xf937423ffffffffcc9,0xfb3f423ffffffffcc7,0xfbbf423ffffffffca7,0xfbff42bffffffffca5,0xfbff42fffffffffc85,
      2,2,2,0xfd7f423ffffffffcc6,0xfdff423ffffffffca6,2,2,0xfd7f463ffffffffca6,2,2,0xf937533ffffffffcc7,0xf937537ffffffffca7,
      0xf97753fffffffffca5,2,0xf9f753fffffffffc85,2,2,0x1fc13522ffefffffd47,0x1fc17562ffefffffd07,2,0x1fc175e2ffefffffd06,0x1fc17fe2ffefffffcc6,0,0x1fc17feaffefffffcc5,
      0x1fc97feeffefffffc85,2,2,0x3fd13522ffefffffd07,0x3ff13522ffefffffd06,0x3ffb3522ffefffffcc6,2,0x3ffbb522ffefffffcc5,0x3ffbf522ffefffffca5,0x3ffff522ffefffffca4,0x3ffff526ffefffffc84,2,
      2,0x1fd37523ffefffffcc7,2,2,2,0x1fd37533ffefffffcc6,0x1fd37537ffefffffca6,2,0x1fc13763ffefffffce7,0x1fc137e3ffefffffce6,0x1fc13fe3ffefffffcc6,0x1fc13febffefffffcc5,
      0x1fc93fefffefffffc85,2,2,0x1fc137e3ffefffffce6,0x1fc13fe3ffefffffcc6,0x1fc13febffefffffcc5,0x1fc93fefffefffffc85,2,2,0x1fc13773ffefffffce6,0x1fd13777ffefffffca6,2,
      2,0x2f823622ffeeffffd0b,0x3fc33722ffeeffffd07,0x3fc37762ffeeffffcc7,2,0x3fc377e2ffeeffffcc6,0x3fc37fe2ffeeffffca6,0x3fc37feaffeeffffca5,2,0x3fd33722ffeeffffce7,2,2,
      0x3fc33763ffeeffffcc7,0x3fc337e3ffeeffffcc6,0x3fc33fe3ffeeffffca6,0x3fc33febffeeffffca5,2,0x3fc33773ffeeffffcc6,2,0x3fa23622ffeeffffd09,0x3fb23622ffeeffffce9,2,0x3fba3622ffeeffffcc9,2,
      0x3fbeb62affeeffffcc6,2,0x3fbef62affeeffffca6,2,2,0x2fa3b622ffeeffffd08,2,0x2fabf622ffeeffffcc8,0x2feff622ffeeffffcc6,2,0x2feff662ffeeffffca6,2,
      0x2faff62affeeffffcc6,2,2,0x2fbbb622ffeeffffcc8,2,0x2fbfb62affeeffffcc6,2,2,0x2f8237a2ffeeffffd09,0x2f8237e3ffeeffffcc9,0x2fc237e3ffeeffffcc8,0x2fc277e3ffeeffffca8,
      0x2fc7f7e3ffeeffffca5,0x2fcff7e3ffeeffffc85,2,2,2,0x2f8337f3ffeeffffcc7,2,2,0x2f823fe2ffeeffffcc9,0x2fc23fe2ffeeffffcc8,0x2fc27fe2ffeeffffca8,0x2fc7ffe2ffeeffffca5,
      0x2fcfffe2ffeeffffc85,2,2,2,0x2f823feaffeeffffcc8,2,0xec0b4a2feeeffffd89,0xfc0f4e2feeeffffd29,2,0xfc5f4e2feeeffffd27,2,0xfddf4e6feeeffffcc7,
      2,2,2,0xfc0f5e2feeeffffd28,0xfc0f7e3feeeffffce8,0,0xfc1f7f3feeeffffce6,0xfd1f7f7feeeffffca6,2,2,2,0x2fc2b6a2feeeffffd09,
      2,0x3fe2b6a2feeeffffd07,0x3ff2b6a2feeeffffce7,2,0x3ffab6a2feeeffffcc7,2,2,0x2fe3b6a2feeeffffd07,2,0x2ffbb6a2feeeffffcc7,2,2,
      0x2fc2b7a2feeeffffd08,0x2fc2b7e3feeeffffcc8,0,0x2fc3b7f3feeeffffcc6,2,2,0xecaf4a2feeeffffd29,0xecff4a2feeeffffd27,2,0xedff4a6feeeffffce7,2,2,
      0xeebf4a2feeeffffd27,2,0x2efbf4a2feeeffffce7,2,0x3efbf4a2feeeffffce6,0x3ffbf4a2feeeffffcc6,2,2,0xec0bee2feeeffffd29,0xec0bfe2feeeffffd28,0xfc0bfe3feeeffffce8,0xfc1bff3feeeffffce6,
      0xfd1bff7feeeffffca6,2,2,2,2,0xec0bfe2feeeffffd28,0xfc0bfe3feeeffffce8,0xfc1bff3feeeffffce6,0xfd1bff7feeeffffca6,2,2,2,
      2,0xec0beeafeeeffffd28,0xec8beeefeeeffffce8,0xeccbefefeeeffffce6,0xedcbefffeeeffffca6,2,2,0xedcfefefeeeffffca6,2,0xeddfefefeeeffffca5,2,0xeecbeeefeeeffffce6,
      0xefcfeeefeeeffffca6,2,0xefdfeeefeeeffffca5,2,2,0xc083422fceeffffdad,0xc2cb42afceeffffda9,0xc3cf42efceeffffd49,2,0xc7df42efceeffffd47,0xd7ff42ffcefffffcc7,0xf7ff42ffcefffffcc6,
      2,2,2,2,0xdfdf46efceeffffce7,2,2,2,0xc3cf43efceeffffd48,0xc3cf43ffceeffffd28,0xc3df53ffceeffffd26,0xd3df77ffceeffffcc6,
      2,2,2,0xd3ff53ffcefffffcc6,0xf3ff53ffcefffffcc5,2,2,2,0x2c3eb42afceeffffd49,2,0x2e3fb42afceeffffd47,0x2f3ff42bfcefffffcc7,
      0x2f7ff42bfcefffffcc6,2,2,2,2,0x2fbfb62afeeeffffcc7,2,2,2,0x2fbfb62affeeffffcc6,0x2fbfb62affefffffca6,2,
      0x3e3eb42afceeffffd47,0x3f3eb42afceeffffd27,2,0x3fbeb62afeeeffffcc7,2,2,2,0x3fbeb62affeeffffcc6,0x3fbeb62affefffffca6,2,0xcaef42afceeffffd49,0xceff42afceeffffd47,
      0xdfff42bfcefffffcc7,2,2,2,2,0xdeff46afceeffffd07,2,2,0xeaff42afceeffffd47,0xfbff42bfcefffffcc7,2,2,
      2,2,0x2faff62afeeeffffcc7,2,0x3faff62afeeeffffcc6,0x3fbff62afeeeffffca6,2,2,0x2faff62affeeffffcc6,0x2faff62affefffffca6,0x2faff62affffffffca5,0x2fbff62affffffffc85,
      2,2,0xc2cbc2efceeffffd69,0xc2cbc3efceeffffd68,0xc3cbc3ffceeffffd28,0xc3dbd3ffceeffffd26,0xd3dbf7ffceeffffcc6,2,2,2,0xd3ffd3ffcefffffca6,0xf3ffd3ffcefffffca5,
      2,0xd7ffd3ffcefffffca5,2,2,2,2,0xc2cbcaefceeffffd68,0xcacbeeefceeffffd08,0xcecbfeefceeffffd06,0xdecbfeffceeffffcc6,2,2,
      0xdecffeefceeffffcc6,2,0xdedffeefceeffffcc5,2,0xeacbfeefceeffffd06,0xfacbfeffceeffffcc6,2,2,2,0xeecbeeefceeffffd06,0xfecfeeefceeffffcc6,2,
      0xfedfeeefceeffffcc5,2,2,0x2c883c22fceeffffd4d,0x3ea83c22fceeffffd4a,0x3fb83c22fceeffffd0a,2,2,2,0x3eba3c22fceeffffd0a,2,0x3ebbbc22fceeffffd08,
      2,0x3ebbfc22fceeffffce8,0x3efffc22fceeffffce6,0x3efffc26fceeffffcc6,2,0x3ffffc62fceeffffca6,2,2,0x2ec8bca2fceeffffd49,0x2fc8fce2fceeffffce9,2,0x2fcdfce2fceeffffce7,
      2,2,0x2fc8fde2fceeffffce8,2,2,0x2ecafca2fceeffffd09,0x2ecffca2fceeffffd07,2,0x2edffca6fceeffffcc7,2,2,0x2eebfca2fceeffffd07,
      2,0x2efbfca2fceeffffce7,2,0x2ec8bee2fceeffffd09,0x2ec8bfe2fceeffffd08,0x2fc8bfe3fceeffffcc8,0x2fc9bff3fceeffffcc6,2,2,2,0x2ec8bfe2fceeffffd08,0x2fc8bfe3fceeffffcc8,
      0x2fc9bff3fceeffffcc6,2,2,2,0x2cacbc2afceeffffd49,0x2cbcfc2efceeffffce9,2,0x2cfdfc2efceeffffce7,2,2,0x2cbcfc3efceeffffce8,0x2cbcfc3ffceeffffcc8,
      0x2cbdfd3ffceeffffcc6,2,2,0x2cbebc2afceeffffd09,2,0x2ebfbc2afceeffffd07,2,2,0x2caefc2afceeffffd09,0x2ceffc2afceeffffd07,2,0x2deffc6afceeffffcc7,
      2,2,0x2eaffc2afceeffffd07,2,2,0x2cacbc2efceeffffd29,0x2cacbc3efceeffffd28,0x2cbcbc3ffceeffffce8,0x2cbdbd3ffceeffffce6,2,2,2,
      0x2c883caafceeffffd4b,0x2c883eeafceeffffd0b,0x2cc83feafceeffffd09,0x2dc83febfceeffffcc9,0x2dc93ffbfceeffffcc7,2,2,2,0x2dc87feafceeffffcc9,2,0x2dcdffeafceeffffcc6,0x2dcfffeafceeffffca6,
      2,2,2,0x2e883feafceeffffd09,0x2f883febfceeffffcc9,0x2f893ffbfceeffffcc7,2,2,2,2,0x2c883caefceeffffd2b,0x2c8c3cbefceeffffd29,
      0x2c9c3cbffceeffffce9,0x2c9d3dbffceeffffce7,2,2,2,0x2c9c7cbefceeffffce9,2,0x2cddfcbefceeffffce6,0x2cdffcbefceeffffcc6,2,2,0x2dddfcfefceeffffca6,
      2,0x2dddfdfefceeffffca5,2
    ] = some [] := by decide +kernel

private theorem chunk_11 :
    checkFlat 19 24 false 0x1000d08bf19bffff 14 16 5 [
      0x4403422fde6ffffdcd,0x4c03422ffe6ffffd8d,0x6c03422ffe6ffffd8c,0x27c23622ffe6ffffd0c,0x37c33722ffe6ffffd09,0x37d33722ffe6ffffce9,2,2,0x37c33763ffe6ffffcc9,0x37c337e3ffe6ffffcc8,0x37c33fe3ffe6ffffca8,0x3fc33febffe6ffffca6,
      2,0x3fcb3febffe6ffffc86,2,0x37c33773ffe6ffffcc8,2,0x3fe23622ffe6ffffd09,0x3ff23622ffe6ffffce9,2,0x3fea3e22ffe6ffffcc9,2,0x3fea3eaaffe6ffffcc7,0x3fea3eeaffe6ffffca7,
      0x3fea3feaffe6ffffca6,0x3fea3febffe6ffffc86,0x3feb3ffbffe6ffffc84,2,2,0x3fea3eaeffe6ffffca7,0x3fee3ebeffe6ffffca5,2,2,0x3ffa3622ffe6ffffcc9,2,2,
      0x27e3b622ffe6ffffd09,2,0x27ebf622ffe6ffffcc9,0x27eff622ffe6ffffcc8,2,2,0x27fbb622ffe6ffffcc9,2,2,0x27c237a2ffe6ffffd0a,0x27c237e3ffe6ffffcca,0,
      0x27c337f3ffe6ffffcc8,2,2,0x27c23fe2ffe6ffffcca,0,0x2fc23feaffe6ffffcc8,2,0x2fca3feaffe6ffffca8,2,0xec0b4a2ffe6ffffd89,0x2fc2b6a2ffe6ffffd09,2,
      0x3fe2b6a2ffe6ffffd07,0x3ff2b6a2ffe6ffffce7,2,0x3ffab6a2ffe6ffffcc7,2,2,0x2fe3b6a2ffe6ffffd07,2,0x2ffbb6a2ffe6ffffcc7,2,2,0x2fc2b7a2ffe6ffffd08,
      0x2fc2b7e3ffe6ffffcc8,0,0x2fc3b7f3ffe6ffffcc6,2,2,0x2ec8bca2ffe6ffffd29,0x3ee8bca2ffe6ffffd27,0x3ff8bca2ffe6ffffce7,2,2,0x3efabca2ffe6ffffce7,2,
      0x3efbbca2ffe6ffffce6,2,2,0x2ec8bcaaffe6ffffd28,0x2ec8bcaeffe6ffffd08,0x2eccbcbeffe6ffffd06,0x2edcbcbfffe6ffffcc6,2,2,0x2edcfcbeffe6ffffcc6,2,0x2eddfcbeffe6ffffcc5,
      2,0xecaf4a2ffe6ffffd29,0xecff4a2ffe6ffffd27,2,0xedff4a6ffe6ffffce7,2,2,0xeebf4a2ffe6ffffd27,2,0x2efbf4a2ffe6ffffce7,2,0x3efbf4a2ffe6ffffce6,
      0x3ffbf4a2ffe6ffffcc6,0x3ffbf5a2ffe6ffffcc5,2,2,0xec0bee2ffe6ffffd29,0xec0bfe2ffe6ffffd28,0xfc0bfe3ffe6ffffce8,0xfc1bff3ffe6ffffce6,0xfd1bff7ffe6ffffca6,2,2,2,
      0x1fc1bfe3ffe6ffffce6,0x3fd1bfe3ffe6ffffca6,0x3ff1bfe3ffe6ffffca5,2,2,2,0xec0bfe2ffe6ffffd28,0xfc0bfe3ffe6ffffce8,0xfc1bff3ffe6ffffce6,0xfd1bff7ffe6ffffca6,2,2,
      2,0x1fc1bfe3ffe6ffffce6,0x3fd1bfe3ffe6ffffca6,0x3ff1bfe3ffe6ffffca5,2,2,2,0xec0beeaffe6ffffd28,0xec8beeeffe6ffffce8,0xeccbefeffe6ffffce6,0xedcbeffffe6ffffca6,2,
      2,0xedcfefeffe6ffffca6,2,0xeddfefeffe6ffffca5,2,2,0x5403422ffe7ffffd6d,0x7403422ffe7ffffd6c,0x27c23622ffe7ffffcec,0x2fc2b6a2ffe7ffffce9,2,2,
      2,0x3fe23622ffe7ffffce9,0x3ff23622ffe7ffffcc9,2,2,2,0x27e3b622ffe7ffffce9,2,2,2,0x27c237a2ffe7ffffcea,2,
      2,0x5413422fff7ffffd6b,0x5513422fff7ffffd4b,0x15753432fff7ffffd47,0x357f3432fff7ffffce7,2,2,2,0x157d7436fff7ffffce7,2,0x157df436fff7ffffce6,0x15fff436fff7ffffca6,
      0x17fff436fff7ffffca5,2,2,0x157d743efff7ffffce6,0x157d7c3efff7ffffcc6,2,0x35753432fff7ffffd27,2,0x15753437fff7ffffd07,0x1575343ffff7ffffd06,0x157d3c3ffff7ffffcc6,2,
      2,0x15753537fff7ffffd06,0x15753777fff7ffffcc6,2,0x157537f7fff7ffffcc5,0x15f53ff7fff7ffffc85,2,2,0x5537423fff7ffffceb,0x773f423fff7ffffce8,2,2,
      2,0x557f423fff7ffffce9,2,2,0x15777433fff7ffffce7,2,2,0x35777433fff7ffffcc7,2,0x15777437fff7ffffcc7,0x1577743ffff7ffffcc6,2,
      0x5537533fff7ffffce9,0x5537537fff7ffffcc9,0x557753ffff7ffffcc7,2,0x55f753ffff7ffffca7,2,2,0x17413522ffe7ffffd69,0x37c33722ffe7ffffce9,2,0x3fe33722ffe7ffffce7,2,
      2,0x37e3b722ffe7ffffce7,2,2,0x37c337a2ffe7ffffce8,2,0x37513522ffe7ffffd29,0x3f713522ffe7ffffd27,0x3ff93d22ffe7ffffcc7,2,2,2,
      0x3f7b3522ffe7ffffce7,2,0x3f7bb522ffe7ffffce6,0x3ffbf522ffe7ffffca6,0x3ffff522ffe7ffffca5,0x3ffff526ffe7ffffc85,2,0x3ffbf5a2ffe7ffffca5,2,2,0x17537523ffe7ffffce9,0x1773f523ffe7ffffce7,
      2,2,0x1757f523ffe7ffffce7,2,2,2,0x17537533ffe7ffffce8,0x17537537ffe7ffffcc8,0x1757753fffe7ffffcc6,2,0x175f753fffe7ffffca6,2,
      0x17413763ffe7ffffd09,0x174137e3ffe7ffffd08,0x17c13fe3ffe7ffffcc8,0x1fc13febffe7ffffcc6,2,2,0x1fc1bfe3ffe7ffffcc6,2,2,0x174137e3ffe7ffffd08,0x17c13fe3ffe7ffffcc8,0x1fc13febffe7ffffcc6,
      2,2,0x1fc1bfe3ffe7ffffcc6,2,2,0x17413773ffe7ffffd08,0x17513777ffe7ffffcc8,0x1755377fffe7ffffcc6,2,2,2,0x5c07462fde6ffffd4d,
      0xfc0f4e2fde6ffffd49,2,0x2fc8fce2fde6ffffce9,0x3fe8fce2fde6ffffce7,0x3ff8fce2fde6ffffcc7,2,2,2,0x2fc8fceafde6ffffce8,0x2fc8fceefde6ffffcc8,0x2fccfcfefde6ffffcc6,2,
      0x2fdcfcfefde6ffffca6,2,0xfcaf4e2fde6ffffd09,0xfebf4e2fde6ffffd07,2,0x2ffbf4e2fde6ffffcc7,2,2,2,0xfc0fee2fde6ffffd09,0xfc0ffe2fde6ffffd08,0xfc0ffe3fde6ffffce8,
      0xfc1fff3fde6ffffce6,0xfd1fff7fde6ffffca6,2,2,2,0xfc0feeafde6ffffd08,0xfc8feeefde6ffffcc8,0xfccfefefde6ffffcc6,2,0xfdcfefefde6ffffca6,2,2,
      0x17c17562fde6ffffd49,2,0x37d17562fde6ffffd09,0x3ff17562fde6ffffd07,0x3ff97d62fde6ffffcc7,2,2,0x3ffb7562fde6ffffcc7,2,2,2,2,
      0x17c17763fde6ffffd09,0x17c177e3fde6ffffd08,0x17c17fe3fde6ffffce8,0x1fc17febfde6ffffce6,0x1fc97feffde6ffffca6,2,2,0x3fc97febfde6ffffca6,0x3fe97febfde6ffffca5,2,2,0x17c17773fde6ffffd08,
      0x17d17777fde6ffffcc8,0x17d5777ffde6ffffcc6,2,0x17dd777ffde6ffffca6,2,2,0x5c5f462fde6ffffd4a,0x5cff462fde6ffffd0a,0x7eff462fde6ffffd08,0x27fff462fde6ffffcc8,2,0x3ffff462fde6ffffcc6,
      0,0x3ffffc62fde6ffffca6,2,2,2,2,0x5ddf466fde6ffffcea,2,2,0x5ddf47efde6ffffce8,0x5ddfc7efde6ffffcc8,0xdddfcfefde6ffffcc6,
      0xdddfefefde6ffffca6,2,0x2dddfcfefde6ffffca6,2,0x5ddf47ffde6ffffcc8,0x5ddf57ffde6ffffcc7,0x5ddf77ffde6ffffca7,0x7ddf7fffde6ffffca5,0x7ddfffffde6ffffc85,0xfddfffffde6ffffc84,0x2fddfffffde6ffffc64,2,
      2,0x5c075e2fde6ffffd4b,0x5c07fe2fde6ffffd0b,0x7c07fe2fde6ffffd0a,2,0xdc07feafde6ffffd09,0xdc87feefde6ffffcc9,0xdcc7ffefde6ffffcc7,2,0xddc7ffefde6ffffca7,2,2,
      0x2dc87feafde6ffffcc9,0x3fe87feafde6ffffcc6,0x3ff87feafde6ffffca6,2,2,2,2,0x5c077e3fde6ffffd0b,0x7c077e3fde6ffffd0a,2,0x5c177f3fde6ffffd09,0x5d177f7fde6ffffcc9,
      0x5d577fffde6ffffcc7,2,0x5dd77fffde6ffffca7,2,2,2
    ] = some [] := by decide +kernel

private theorem chunk_12 :
    checkFlat 19 20 false 0x1000d08bf19bffff 14 16 5 [
      0x4043422fc7effffdcd,0x40c3422fc7effffdad,0xc2cb42afc7effffda9,0x2c3eb42afc7effffd49,2,0x2e3fb42afc7effffd47,0x2f3ff42bfc7fffffcc7,0x2f7ff42bfc7fffffcc6,2,2,2,0x2f3ff42bfd7fffffcc6,
      0x2f3ff42bff7fffffca6,0x2f3ff42bffffffffca5,0x2fbff42bffffffffc85,2,0x2fbfb62afe7effffcc7,2,2,2,2,0x3e3eb42afc7effffd47,0x3f3eb42afc7effffd27,2,
      0x3fbeb62afe7effffcc7,2,2,2,2,0xcaef42afc7effffd49,0xceff42afc7effffd47,0xdfff42bfc7fffffcc7,2,2,2,0xdfff42bfd7fffffcc6,
      0xdfff42bff7fffffca6,2,0xdeff46afc7effffd07,2,2,0xeaff42afc7effffd47,0xfbff42bfc7fffffcc7,2,2,2,0xfbff42bfd7fffffcc6,0xfbff42bff7fffffca6,
      2,0x2faff62afe7effffcc7,2,0x3faff62afe7effffcc6,0x3fbff62afe7effffca6,0x3fbff63afe7effffca5,2,2,2,2,0x2cacbc2afc7effffd49,0x3eacbc2afc7effffd47,
      0x3fbcbc2afc7effffd07,2,2,0x3faebe2afe7effffcc7,2,0x3fafbe2afe7effffcc6,2,2,2,2,0x2cacbcaafc7effffd48,0x2cacbeeafc7effffd08,
      0x2cecbfeafc7effffd06,0x2decbfebfc7effffcc6,2,2,0x2decffeafc7effffcc6,2,0x2dedffeafc7effffcc5,2,0x2eacbfeafc7effffd06,0x2facbfebfc7effffcc6,2,2,
      0x2faebfeafe7effffca6,2,0x2fafbfeafe7effffca5,2,2,0xc2cbc2efc7effffd69,0xc2cbc3efc7effffd68,0xc3cbc3ffc7effffd28,0xc3dbd3ffc7effffd26,0xd3dbf7ffc7effffcc6,2,2,
      2,0xd3ffd3ffc7fffffca6,0xf3ffd3ffc7fffffca5,2,0xd7ffd3ffc7fffffca5,2,2,0xd3ffd3ffd7fffffca5,0xd3ffd3fff7fffffc85,2,0x1c3dbc3ffc7effffd26,0x1d3ffc3ffc7fffffca6,
      0x1f3ffc3ffc7fffffca5,2,0x1d7ffc3ffc7fffffca5,2,2,0x1d3ffc3ffd7fffffca5,0x1d3ffc3fff7fffffc85,2,0x3d3dbc3ffc7effffce6,0x3f3dbc3ffc7effffce5,2,2,
      0xc2cbcaefc7effffd68,0xcacbeeefc7effffd08,0xcecbfeefc7effffd06,0xdecbfeffc7effffcc6,2,2,0xdecffeefc7effffcc6,2,0xdedffeefc7effffcc5,2,0xeacbfeefc7effffd06,0xfacbfeffc7effffcc6,
      2,2,2,2,0x4143422fc7fffffd8d,0x4153422fd7fffffd8b,0x5153422ff7fffffd4b,0x7153422ffffffffd49,0x7953422ffffffffd29,2,0x27973622ffffffffcc9,2,
      0x3fb73622ffffffffcc6,0,2,0x3fbf3622ffffffffca6,2,0x27b7b622ffffffffcc7,2,0x27bfb622ffffffffca7,0x2fbfb62affffffffca5,0x2fbfbe2affffffffc85,0x2fbfbeaaffffffffc84,0x2fbfbeeaffffffffc64,
      2,2,0x279737a2ffffffffcc7,2,2,0x17553522ff7fffffd47,0x37d73722ff7fffffcc7,2,2,2,0x37d737a2ff7fffffcc6,2,
      0x17d57562ff7fffffce7,2,0x17d5f562ff7fffffce6,0x17dff562ff7fffffca6,0x17fff562ff7fffffca5,0x37fff562ff7fffffc85,0x3ffff562ff7fffffc84,0x3ffffd62ff7fffffc64,2,2,0x17d575e2ff7fffffce6,0x17d57fe2ff7fffffca6,
      0,2,0x37553522ff7fffffd27,2,0x17553763ff7fffffce7,0x175537e3ff7fffffce6,0x17d53fe3ff7fffffca6,2,2,0x175537e3ff7fffffce6,0x17d53fe3ff7fffffca6,2,
      2,0x17553773ff7fffffce6,0x17553777ff7fffffcc6,0x1755377fff7fffffcc5,0x175d3f7fff7fffffc85,2,2,0x5177423fd7fffffd0b,0x737f423fd7fffffd08,0x7bff423fd7fffffcc8,0xfbff42bfd7fffffcc6,2,
      2,2,0x273ff423fd7fffffcc8,0x2f3ff42bfd7fffffcc6,2,2,0x3f3ff423fd7fffffcc6,0,2,2,0x557f423fd7fffffd09,0x5dff423fd7fffffcc9,
      0xdfff42bfd7fffffcc6,0x2dfff42bfd7fffffca6,2,2,2,2,0x5d7f463fd7fffffcc9,2,0x5d7f5e3fd7fffffcc7,2,0x5d7f7e3fd7fffffca7,0x7d7f7e3fd7fffffca6,
      2,0x17577523fd7fffffd07,2,0x17d77563fd7fffffcc7,2,0x17d775e3fd7fffffcc6,2,0x37577523fd7fffffce7,2,0x17577763fd7fffffcc7,0x175777e3fd7fffffcc6,2,
      0x175777e3fd7fffffcc6,2,0x5177533fd7fffffd09,0x5177537fd7fffffce9,0x517753ffd7fffffce8,0x51f7d3ffd7fffffca8,0xd1f7dbffd7fffffca6,2,2,0xd3ffd3ffd7fffffca5,0x2d3ffd3ffd7fffffc85,2,
      0xdbffd3ffd7fffffc85,2,2,0x5177773fd7fffffcc9,0x71777f3fd7fffffcc7,2,2,0x55777f3fd7fffffcc7,2,0x5d777f3fd7fffffca7,2,0x14353432fc7fffffd89,
      0x343f3432fc7fffffd29,2,0x363fb432fc7fffffd27,0x36bff432fc7fffffce7,0x36fff432fc7fffffce6,0x37fff472fc7fffffca6,2,2,2,2,0x3e3f3432fc7fffffd27,0x3ebf3c32fc7fffffce7,
      2,2,2,0x15377433fc7fffffd09,0x1737f433fc7fffffd07,0x17bff433fc7fffffcc7,2,2,2,0x1577f433fc7fffffd07,0x15fff433fc7fffffcc7,2,
      2,0x15f7f473fc7fffffcc7,2,2,2,0x15377533fc7fffffd08,0x15377773fc7fffffcc8,0x173777f3fc7fffffcc6,2,2,0x157777f3fc7fffffcc6,2,
      0x15f777f3fc7fffffca6,2,0x35353432fc7fffffd49,0x3f353432fc7fffffd47,0x3fbd3c32fc7fffffce7,2,2,2,0x3fb73632fe7fffffcc7,2,0x3fb7b632fe7fffffcc6,2,
      2,2,2,0x14353437fc7fffffd49,0x1435343ffc7fffffd48,0x143d3c3ffc7fffffd08,0x1c3d3cbffc7fffffd06,0x1cbd3efffc7fffffca6,2,2,2,0x3cbd3cbffc7fffffcc6,
      0x3ebd3cbffc7fffffcc5,2,2,0x1c3dbc3ffc7fffffd06,0x1cbffc3ffc7fffffca6,0x1cfffc3ffc7fffffca5,2,0x1ebffc3ffc7fffffca5,2,2,0x3cbdbc3ffc7fffffcc6,0x3ebdbc3ffc7fffffcc5,
      2,2,0x14353537fc7fffffd48,0x15353777fc7fffffce8,0x173537f7fc7fffffce6,0x17b53ff7fc7fffffca6,2,2,2,0x157537f7fc7fffffce6,0x15f53ff7fc7fffffca6,2,
      2,0x15f577f7fc7fffffca6,2,0x15f5f7f7fc7fffffca5,2,2,0x41c7426fc7effffd4d,0xc3cf42efc7effffd49,0x2c3ef42efc7effffd09,0x2e3ff42efc7effffd07,2,2,
      0x3e3ef42efc7effffd07,0x3f3ef42efc7effffce7,2,2,0xcbef42efc7effffd09,0xebff42efc7effffd07,2,2,2,0x2cbcfc2efc7effffce9,0x3ebcfc2efc7effffce7,0x3fbcfc2efc7effffcc7,
      2,2,2,0x2cbcfcaefc7effffce8,2,0xc3cfc2efc7effffd29,0xc3cfcaefc7effffd28,0xcbcfeeefc7effffcc8,0xcfcffeefc7effffcc6,2,0xdfcffeefc7effffca6,2,
      0xebcffeefc7effffcc6,2,2,2,0x143d7436fc7effffd49,0x343f7436fc7effffd09,0x363ff436fc7effffd07,0x36bff436fc7effffce7,2,2,0x3e3f7436fc7effffd07,0x3ebf7c36fc7effffcc7,
      2,2,2,2,0x353d7436fc7effffd09,0x3f3d7436fc7effffd07,0x3fbd7c36fc7effffcc7,2,2,2,2,0x143d7437fc7effffd29,
      0x143d7537fc7effffd28,0x153d7777fc7effffcc8,0x173d77f7fc7effffcc6,2,2,0x157d77f7fc7effffcc6,2,0x15fd77f7fc7effffca6,2,2,0x45df426fc7effffd4a,0x4dff426fc7effffd0a,
      0x6fff426fc7effffd08,0x26fff426fc7effffce8,0x3efff426fc7effffce6,0x3ffff426fc7effffcc6,2,0x3efffc26fc7effffcc6,2,2,2,2,0x5ddf466fc7effffcea,2,
      2,0x5ddf5e6fc7effffce8,2,2,0x41c743efc7effffd4b,0x41c7c3efc7effffd2b,0xc1c7cbefc7effffd29,0xc9c7efefc7effffcc9,0xcdc7ffefc7effffcc7,2,0xddc7ffefc7effffca7,2,
      0xe9c7ffefc7effffcc7,2,2,2,0x2c9c7cbefc7effffce9,0x3ebc7cbefc7effffce6,0x3fbc7cbefc7effffcc6,2,2,0x3ebe7cbefc7effffcc6,2,2,
      0x41c743ffc7effffd2b,0x41d753ffc7effffd29,0x51d777ffc7effffcc9,0x71d77fffc7effffcc7,2,2,0x55d77fffc7effffcc7,2,0x5dd77fffc7effffca7,2,2,0x51f753ffc7fffffcc9,
      0x73ff53ffc7fffffcc6,0x7bff53ffc7fffffca6,2,0x273ff53ffc7fffffca6,2,2,2,0x51f753ffd7fffffcc8,0x51f753fff7fffffca8,0x71f753fffffffffca6,0x79f753fffffffffc86,2,
      2
    ] = some [] := by decide +kernel

private theorem chunk_13 :
    checkFlat 19 60 false 0x1000d08bf19bffff 14 16 6 [
      0x1c443422fc66ffffdcc,0x3ccc3c22fc66ffffd4c,0x3eec3c22fc66ffffd4a,2,0x3efe3c22fc66ffffd0a,0x3eff3c32fc76ffffd07,2,0x3eff3c37fc76ffffcc7,2,0x3eff3d37fc76ffffcc6,2,0x3eff3c32fc77ffffce7,
      0x3eff3c32fd77ffffce6,0x3fff3c32ff77ffffca6,2,0x3fff3d32ff77ffffca5,2,0x3effbc22fc66ffffd08,2,2,0x3eccbca2fce6ffffd48,2,0x3ecefca2fce6ffffd08,0x3ecffca2fce6ffffd07,
      2,2,0x3eccbee2fce6ffffd08,0x3eccbfe2fce6ffffd07,0x3fccbfe3fce6ffffcc7,2,2,0x3eccbfe2fce6ffffd07,0x3fccbfe3fce6ffffcc7,2,2,0x3eccbca2fee6ffffd28,
      0x3eccbca2ffe6ffffd27,0x3fccbca2ffe7ffffce7,2,2,0x3cecbc2afc6effffd48,0x3cfebc2afc6effffd08,2,2,0x3ceefc2afc6effffd08,0x3ceffc2afc6effffd07,2,2,
      0x3cecbc2efc6effffd28,0x3cecbc3efc6effffd27,0x3cfcbc3ffc6effffce7,2,2,0,0x3ccc3caafc66ffffd4a,0x3ccc3eeafc66ffffd0a,0x3ccc3feafc66ffffd09,0x3dcc3febfc66ffffcc9,0x3dcd3ffbfc66ffffcc7,2,
      2,0x3fcd3febfd66ffffcc6,2,2,2,0x3ecc3feafc66ffffd08,0x3fcc3febfc66ffffcc8,0x3fcd3ffbfc66ffffcc6,2,2,0x3fcd3febfd66ffffcc6,2,
      2,2,0x3ccc3caefc66ffffd2a,0x3ccc3cbefc66ffffd29,0x3cdc3cbffc66ffffce9,0x3cdd3dbffc66ffffce7,2,2,0x3cfd3cbffc76ffffce6,0x3cff3cbffc76ffffcc6,2,2,
      0x3cfd3cbffc77ffffcc6,0x3cfd3cbffd77ffffcc5,0x3dfd3cbfff77ffffc85,2,2,0x3d543422fc66ffffd6c,0x3f743422fc66ffffd6a,0x3ff63622fe66ffffcea,0x3ff6b6a2fee6ffffce7,2,2,0,
      0x3ff7b622fe66ffffce8,2,2,0x3ff637a2fe66ffffce8,2,2,0x3ff63622ffe6ffffce8,0x3ff63622ffe7ffffcc8,0x3ff73622fff7ffffcc6,0,2,0,
      0x3f7e3422fc66ffffd2a,0x3f7eb42afc6effffd27,0x3ffef42afc6effffce7,0x3ffff42afc6effffce6,0x3ffff42bfc6fffffca6,2,2,2,0x3f7ebc2efc6effffce7,0x3f7ebc3efc6effffce6,0x3f7ebc3ffc6effffcc6,2,
      0x3f7ebcaefc6effffce6,2,0,0x3f7fb422fc66ffffd28,0x3f7ff423fc67ffffcc8,0,0x3f7ff533fc67ffffcc6,0x3f7ff537fc67ffffca6,0x3f7ff53ffc67ffffca5,0x3f7ffd3ffc67ffffc85,0x3f7ffdbffc67ffffc84,2,
      2,0x3f7ff423fd77ffffcc6,0,0x3f7ff423ff77ffffca6,0x3f7ff423fff7ffffca5,0x3ffff423fff7ffffc85,0x3ffff4a3fff7ffffc84,2,0x3ffff422fc66ffffce8,0,0x3ffff4a2fce6ffffce6,2,
      0x3ffff4a2fee6ffffcc6,0x3ffff4a2ffe6ffffcc5,0x3ffff4a2ffe7ffffca5,2,0x3f553522fd66ffffd68,0x3fd73722ff66ffffce8,2,2,0x3fd737a2ff66ffffce7,2,2,0x3f577523fd67ffffce8,
      2,0x3f57f523fd67ffffce7,2,0x3f577533fd67ffffce7,0x3f577537fd67ffffcc7,0x3f57753ffd67ffffcc6,2,2,0x3f553763fd66ffffd08,0x3f5537e3fd66ffffd07,0x3fd53fe3fd66ffffcc7,0x3fd53febfd66ffffcc6,
      2,2,0x3f5537e3fd66ffffd07,0x3fd53fe3fd66ffffcc7,0x3fd53febfd66ffffcc6,2,2,0x3f553773fd66ffffd07,0x3f553777fd66ffffce7,0x3f55377ffd66ffffce6,0x3f5d3f7ffd66ffffca6,0x3f5d3ffffd66ffffca5,
      0x3fdd3ffffd66ffffc85,2,2,0x3f553522ff67ffffd28,0x3f553522ffe7ffffd27,0x3fd53522ffe7ffffd07,2,2,0x3d753432fc76ffffd68,0x3d7f3432fc76ffffd28,2,2,
      0x3d777433fc77ffffce8,2,0x3d77f433fc77ffffce7,2,0x3d777533fc77ffffce7,2,0x3d777433fd77ffffce7,0x3d777433ff77ffffcc7,2,0x3d753437fc76ffffd28,0x3d75343ffc76ffffd27,0x3d7d3c3ffc76ffffce7,
      0x3d7d3cbffc76ffffce6,2,2,0x3d753537fc76ffffd27,0x3d753777fc76ffffce7,2,0x3d7537f7fc76ffffce6,0x3df53ff7fc76ffffca6,0x3df53ffffc76ffffca5,0x3dfd3ffffc76ffffc85,2,2,
      0x3d753432fc77ffffd48,0x3d753432fd77ffffd47,0x3d753432ff77ffffd27,2,0x1dc47462fc66ffffd4c,0x1fc4f4e2fce6ffffd48,2,0x1fcef4e2fce6ffffd08,2,2,0x1fc4fee2fce6ffffd08,0x1fc4ffe2fce6ffffd07,
      0x1fc4ffe3fce6ffffce7,2,0x1fc4feeafce6ffffd07,0x1fccfeeefce6ffffcc7,0x1fccfefefce6ffffcc6,2,2,0x1fc4f4e2fee6ffffd28,0x1fc4f4e2ffe6ffffd27,0x1fc4f4e2ffe7ffffd07,2,0x1fc57562fd66ffffd48,
      2,2,0x1fc57763fd66ffffd08,0x1fc577e3fd66ffffd07,0x1fc57fe3fd66ffffce7,0x1fc57febfd66ffffce6,0x1fcd7feffd66ffffca6,0x1fcd7ffffd66ffffca5,0x1fdd7ffffd66ffffc85,2,2,0x1fc57773fd66ffffd07,
      0x1fd57777fd66ffffcc7,0x1fd5777ffd66ffffcc6,2,2,0x1fc57562ff67ffffd08,2,0x1fc57562ff77ffffd07,0x1fd57562ff77ffffce7,2,0x1dc5f462fc66ffffd4a,0x1dcff462fc66ffffd0a,0x1feff462fc66ffffd08,
      0x3ffff462fc66ffffcc8,0x3ffff472fc76ffffcc6,2,0x3ffff472fc77ffffca6,0x3ffff472fd77ffffca5,0x3ffff472ff77ffffc85,2,0,2,0x1deff46afc6effffd07,0x3dfff46afc6effffcc7,2,
      0x3ffff46afc6effffcc6,2,0x1deffc6efc6effffcc7,0x1deffc7efc6effffcc6,2,0x1deffceefc6effffcc6,0x1deffeeefc6effffca6,2,0,2,0x1dc475e2fc66ffffd4a,0x1dc47fe2fc66ffffd0a,
      0x1fc47fe2fc66ffffd09,2,0x1dc47feafc66ffffd09,0x1dcc7feefc66ffffcc9,0x1dcc7ffefc66ffffcc8,2,0x1decffeefc6effffcc6,2,0x1deeffeefc6effffca6,2,0,0x1dc477e3fc66ffffd0a,
      0x1fc477e3fc66ffffd09,2,0x1dc577f3fc66ffffd08,0x1dd577f7fc66ffffcc8,0x1dd577fffc66ffffcc7,2,0x1df577f7fc76ffffcc6,2,0x1df577f7fc77ffffca6,0x1df577f7fd77ffffca5,0x1df577f7ff77ffffc85,2,
      2,0x1c5c7426fc66ffffd4c,0x1c7cf42efc6effffd48,0x3c7ef42efc6effffd08,2,0x3e7ef42efc6effffd07,2,0x1cfef42efc6effffd08,2,2,0x1c7cfc2efc6effffd28,0x1c7cfcaefc6effffd27,
      0x1cfcfeeefc6effffcc7,0x1cfcffeefc6effffcc6,2,2,2,0,0x1c7d7436fc76ffffd48,0x3c7f7436fc76ffffd08,2,0x3e7f7436fc76ffffd07,2,2,
      0x1c7d7437fc76ffffd28,0x1c7d7537fc76ffffd27,0x1d7d7777fc76ffffcc7,2,0x1d7d77f7fc76ffffcc6,2,2,0x1c7d7436fc77ffffd28,0x1c7d7436fd77ffffd27,0x1d7d7436ff77ffffce7,2,2,
      0x1c5df426fc66ffffd4a,0x1cdff426fc66ffffd0a,0x1efff426fc66ffffd08,2,2,0x1edff4a6fce6ffffd07,2,2,0x1edff4a6fee6ffffce7,0x1edff4a6ffe6ffffce6,0x1fdff4a6ffe7ffffca6,2,
      0x1fdff5a6ffe7ffffca5,2,2,0x1c5c743efc66ffffd4a,0x1c5c7c3efc66ffffd2a,0x1c5c7cbefc66ffffd29,0x1cdc7efefc66ffffcc9,0x1cdc7ffefc66ffffcc8,2,0x1edc7ffefc66ffffcc7,2,2,
      0x1edcfefefce6ffffcc6,2,0x1edefefefce6ffffca6,2,0x1edcfefefee6ffffca6,0x1edcfefeffe6ffffca5,2,0x1c5c743ffc66ffffd2a,0x1c5d753ffc66ffffd28,0x1d5d777ffc66ffffcc8,0x1f5d77fffc66ffffcc6,2,
      2,0x1d5d77fffc66ffffcc7,2,0x1f5d777ffd66ffffcc6,2,2,0x1d5f753ffc67ffffcc8,2,0x1f5f753ffd67ffffcc6,2,0x1f5f753fff67ffffca6,0x1f5f753fffe7ffffca5,
      0x1fdf753fffe7ffffc85,2,0x1d5f753ffd77ffffcc6,0,0x1d5f753fff77ffffca6,2
    ] = some [] := by decide +kernel

private theorem chunk_14 :
    checkFlat 19 27 false 0x400c48bcd8fffff 14 16 5 [
      0x3003122f3e3ffffdce,0x3803122fbe3ffffd8e,0xb803122ffebffffd8b,0xf803122ffefffffd4b,0xf843122ffffffffd49,0xf943122ffffffffd29,2,0xf9c7126ffffffffcc9,0xfbcf12effffffffcc6,2,0xfbef12effffffffca6,0xfbff12effffffffca5,
      0xfbff12fffffffffc85,2,0xfbcf92effffffffca6,2,2,0xfddf126ffffffffcc6,0xfdff126ffffffffca6,0xffff126ffffffffca5,0x2ffff126ffffffffc85,2,2,0xfddf166ffffffffca6,
      2,0xf9c753effffffffcc6,0xf9c7d3effffffffca6,0xf9c7dbeffffffffca5,2,0xf9c753fffffffffca6,0xf9d753fffffffffca5,0xf9f753fffffffffc85,2,2,0x1fc43522ffefffffd47,0x3fd43522ffefffffd07,
      0x3ff43522ffefffffd06,0x3ffe3522ffefffffcc6,2,2,2,0x1fc47562ffefffffd07,2,0x1fc475e2ffefffffd06,0x1fc47fe2ffefffffcc6,0,0x1fc47feaffefffffcc5,0x1fcc7feeffefffffc85,
      0x1fcc7ffeffefffffc84,2,2,0x1fdc7526ffefffffcc7,2,2,2,2,0x1fc43d66ffefffffce7,2,0x1fc43de6ffefffffce6,2,
      2,0xb883122ffefffffd4b,0xb8c3122ffffffffd49,0xb9c3122ffffffffd29,2,0xf9c7126ffffffffcc9,2,0xfddf126ffffffffcc6,0xfdff126ffffffffca6,0xffff126ffffffffca5,0x2ffff126ffffffffc85,2,
      2,0xfddf166ffffffffca6,2,0x1fdc7526ffffffffcc6,0x3fdc7526ffffffffca6,0x3ffc7526ffffffffca5,0x3ffe7526ffffffffc85,2,0x1fdc7566ffffffffca6,0x1fdc75e6ffffffffca5,2,2,
      0xf9c753effffffffcc6,0xf9c7d3effffffffca6,0xf9c7dbeffffffffca5,2,0xf9c753fffffffffca6,0xf9d753fffffffffca5,0xf9f753fffffffffc85,2,2,0xbacb12affefffffd47,0xfbcf12effefffffcc7,2,
      2,2,2,0x2bbeb12affefffffce7,2,0x2bbfb12affefffffce6,0x2bbff12bffefffffca6,0x2bfff12bffefffffca5,2,0x2bbff13bffefffffca5,0x2bbff13fffefffffc85,0x2bbff53fffefffffc84,
      2,0x3bbeb12affefffffce6,0x3fbeb12affefffffcc6,2,0xbaef12affefffffd07,2,0xbaff12affefffffd06,0xbbff12bffefffffcc6,2,0xbbff13bffefffffcc5,0xbbff13fffefffffca5,0xbbff53fffefffffca4,
      2,0xbacb92effefffffd07,2,2,0x2f883922ffebffffd0b,0x3fcc3d22ffebffffd07,0x3fdc3d22ffebffffce7,2,0x3fcc7d62ffebffffcc7,2,0x3fcc7de2ffebffffcc6,2,
      2,0x3fcc3d66ffebffffcc7,0x3fcc3de6ffebffffcc6,2,2,0x3fa83922ffebffffd09,0x3fb83922ffebffffce9,2,0x3fba3922ffebffffcc9,2,0x3fbbb922ffebffffcc7,2,
      0x3fbbf922ffebffffca7,0x3ffff922ffebffffca5,2,0x3ffff962ffebffffc85,2,0x2facb92affebffffd07,2,0x2fbeb92affebffffcc7,2,0x2fbfb92affebffffcc6,2,0x2faef92affebffffcc7,
      2,0x2faff92affebffffcc6,2,0x2facb92effebffffce7,2,0x2f883daaffebffffd08,0x2f883deeffebffffcc8,0x2fc83deeffebffffcc7,0x2fc87deeffebffffca7,2,0x2f8c3dfeffebffffcc6,2,
      2,0x2f883feaffebffffcc8,0x2fc83feaffebffffcc7,0x2fc87feaffebffffca7,2,0,0x2f883daeffebffffce8,0x2f8c3dbeffebffffce6,0x2f9c3dbfffebffffca6,0x2f9d3dbfffebffffca5,2,2,
      2,0xbc0b1a2fbe3ffffd8a,0xfc0f1e2fbe3ffffd2a,2,0xfc5f1e2fbe3ffffd28,0xfd7f1e3fbe3ffffcc8,0xff7f1e3fbe3ffffcc7,2,2,0xfd7f1f3fbe3ffffcc7,0xfd7f1f7fbe3ffffca7,0xfd7f5fffbe3ffffca5,
      2,2,2,0xfc0f5e2fbe3ffffd29,0xfc0fde6fbe3ffffce9,0xfc0fdeefbe3ffffce8,0xfc8fdeefbe3ffffcc8,0xfecfdeefbebffffcc5,0xffcfdeefbefffffc85,2,2,2,
      0xfecfdeefbefffffca5,2,0xfc4fdfefbe3ffffce6,0xfccfdfefbe3ffffcc6,2,0xfd4fdfffbe3ffffca6,0xfd5fdfffbe3ffffca5,0xfd7fdfffbe3ffffc85,0xff7fdfffbe3ffffc84,2,2,2,
      0x2fc8b9a2fbe3ffffd0a,2,0x3fe8b9a2fbe3ffffd08,0x3ff8b9a2fbe3ffffce8,2,0x3ffab9a2fbe3ffffcc8,2,0x3ffbb9a2fbe3ffffcc7,2,2,0x2fc8bdaafbe3ffffd08,0x2fc8bdeefbe3ffffcc8,
      0,0x2fccbdfefbe3ffffcc6,2,2,0x2fc8bdaefbe3ffffce8,0x2fccbdbefbe3ffffce6,0x2fdcbdbffbe3ffffca6,0x2fddbdbffbe3ffffca5,2,2,2,0xbcaf1a2fbe3ffffd2a,
      0xbcff1a2fbe3ffffd28,0xbdff1a3fbe3ffffce8,2,0xbdff1b3fbe3ffffce7,0xbdff1b7fbe3ffffcc7,0xbdff5bffbe3ffffcc5,2,2,2,0xbebf1a2fbe3ffffd28,0xbfbf1a3fbe3ffffce8,2,
      0xbfbf1b3fbe3ffffce7,0xbfbf1b7fbe3ffffcc7,2,0x2bfbf1a2fbe3ffffce8,2,0x3bfbf1a2fbe3ffffce7,0x3ffbf1a2fbe3ffffcc7,2,2,0xbc0bbe2fbe3ffffd2a,0xbc0bfe2fbe3ffffd29,0xfc0bfe6fbe3ffffce9,
      0xfc4bffefbe3ffffce6,0xfccbffefbe3ffffcc6,2,0xfd4bffffbe3ffffca6,0xfd5bffffbe3ffffca5,2,2,2,0x1fc4bfe6ffe3ffffce6,0x3fd4bfe6ffe3ffffca6,0x3ff4bfe6ffe3ffffca5,2,
      2,2,0x1fc4bfe6ffe7ffffcc6,2,0,0xbc0bfeafbe3ffffd28,0xfc0bfeefbe3ffffce8,0xfc4bffefbe3ffffce6,0xfd4bffffbe3ffffca6,0xfd5bffffbe3ffffca5,2,2,
      2,2,0xbc8bfeefbe3ffffce8,0xbccbffefbe3ffffce6,0xbdcbffffbe3ffffca6,0xbddbffffbe3ffffca5,2,2,2,2,0x23823322f3e3ffffd4e,0x2bc2b3a2f3e3ffffd4a,
      0x2fc2f3e2f3e3ffffcea,2,0x2fc7f3e2f3e3ffffce8,2,2,0x2fc2f7e2f3e3ffffce9,2,2,0x2bcaf3a2f3e3ffffd0a,0x2bcff3a2f3e3ffffd08,0x2bdff3a3f3e3ffffcc8,2,
      0x2bdff3b3f3e3ffffcc7,0x2bdff3b7f3e3ffffca7,0x2bdff7bff3e3ffffca5,2,2,2,2,0x2bc2bbe2f3e3ffffd0a,0x2bc2bfe2f3e3ffffd09,0x2fc2bfe6f3e3ffffcc9,0x2fc6bffef3e3ffffcc6,0x2fcebffef3e3ffffca6,
      2,2,2,0x3fc6bfe6f7e3ffffcc6,0x3fd6bfe6f7e3ffffca6,2,2,2,0x2bc2bfeaf3e3ffffd08,0x2fc2bfeef3e3ffffcc8,0x2fc6bffef3e3ffffcc6,2,
      2,2,0x2bcabfeef3e3ffffcc8,0x2bcebffef3e3ffffcc6,2,2,2,0x3ba23322f3e3ffffd4b,0x3fb23322f3e3ffffd0b,0x3ff63722f7e3ffffd07,0x3ff67762f7e3ffffcc7,2,
      0x3ff677e2f7e3ffffcc6,0x3ff67fe2f7e3ffffca6,0x3ff67feaf7e3ffffca5,2,2,2,0x3ff63722ffe7ffffcc7,0x3ff63722ffefffffcc6,0x3ffe3722ffefffffca6,2,2,0x3fb73332f3f3ffffd07,
      2,0x3fb77333f3f3ffffcc7,2,0,0x3fb73337f3f3ffffcc7,2,0,0x3fb73332f3f7ffffce7,2,2,0x3bba3322f3e3ffffd0b,0x3bbf3332f3f3ffffd07,
      2,0x3bbf7333f3f3ffffcc7,2,0,0x3bbf3337f3f3ffffcc7,2,0,0x3bbf3332f3f7ffffce7,2,0x3bbeb32af3ebffffd07,2,0x3bbef32af3ebffffce7,
      2,0x3bbebb2ef3ebffffcc7,2,2,0x3bbeb32afbefffffcc7,2,0x3bbeb32affefffffcc6,0x3fbeb32affefffffca6,2,0x23a3b322f3e3ffffd4b,0x23b3f323f3e3ffffceb,0x23f7f323f3e3ffffce9,
      2,2,0x33b7f333f3f3ffffce7,2,0x37b7f333f3f3ffffcc7,2,0x33b7f337f3f3ffffcc7,2,0x33b7f333f3f7ffffcc7,2,0x23b3f333f3e3ffffcea,0x23b3f337f3e3ffffcca,
      0x23b7f73ff3e3ffffcc7,2,2,2,0x23abf322f3e3ffffd0b,0x23eff322f3e3ffffd09,2,0x27eff362f3e3ffffcc9,2,0x27eff7e2f3e3ffffcc7,0x27efffe2f3e3ffffca7,0x2fefffeaf3e3ffffca5,
      0x2fefffeef3e3ffffc85,0x2feffffef3e3ffffc84,2,0x2fefffeafbe3ffffc85,2,2,0x2baff32af3ebffffd07,2,2,0x2baffb2ef3ebffffcc7,2,2,
      0x2baff32afbefffffcc7,2,0x2baff32affefffffcc6,0x2faff32affefffffca6,2,0x23bbb322f3e3ffffd0b,0x33bfb332f3f3ffffd07,2,0x37bfb332f3f3ffffce7,2,0x33bfb337f3f3ffffcc7,2,
      0,0x33bfb332f3f7ffffce7,2,0x2bbfb32af3ebffffd07,2,2,0x2bbfbb2ef3ebffffcc7,2,2,0x2bbfb32afbefffffcc7,2,0x2bbfb32affefffffcc6,
      0x2fbfb32affefffffca6,2,0x238233a2f3e3ffffd4d,0x23823be2f3e3ffffd0d,0x23c23fe2f3e3ffffd0b,0x27c23fe6f3e3ffffccb,0x27c63ffef3e3ffffcc8,0x27ce3ffef3e3ffffca8,2,2,2,0x3fc63fe6f7e3ffffcc7,
      2,0x3fd63fe6f7e3ffffca7,2,2,2,0x27c27fe2f3e3ffffccb,0x3fc67fe2f7e3ffffcc7,2,0x3fd67fe2f7e3ffffca7,2,2,2,
      0x27c7ffe2f3e3ffffcc8,0x27cfffe2f3e3ffffca8,2,2,2,0x2b823feaf3e3ffffd0a,0x2f823feef3e3ffffcca,0x2f863ffef3e3ffffcc8,2,2,0x3fc63feef7e3ffffcc6,0x3fd63feef7e3ffffca6,
      2,0x3fc67feef7e3ffffca6,2,2,2,0x2b8a3feef3e3ffffcca,0x2b8e3ffef3e3ffffcc8,2,2,0x2baebfeef3ebffffcc6,2,0x2bbebfeef3ebffffca6,
      2,0x2baeffeef3ebffffca6,2,2,2
    ] = some [] := by decide +kernel

private theorem chunk_15 :
    checkFlat 19 24 false 0x400c48bcd8fffff 14 16 5 [
      0x1403122f7e3ffffdcd,0x1c03122ffe3ffffd8d,0x9c03122ffebffffd8b,0x9c83122ffefffffd4b,0x9cc3122ffffffffd49,0x9dc3122ffffffffd29,2,0xddc7126ffffffffcc9,2,0xdddf126ffffffffcc7,0xddff126ffffffffca7,0xffff126ffffffffca5,
      0x2ffff126ffffffffc85,2,2,2,0x1ddc7526ffffffffcc7,0x3ddc7526ffffffffca7,0x3ffc7526ffffffffca5,2,0x3ffe7526ffffffffc85,2,2,0xddc753effffffffcc6,
      0xddc7d3effffffffca6,0xddc7dbeffffffffca5,2,0xddc753fffffffffca6,0xddd753fffffffffca5,0xddf753fffffffffc85,2,2,0x9ecb12affefffffd47,0xdfcf12effefffffcc7,2,0xdfdf12effefffffcc6,
      2,2,2,0x29feb12affefffffce7,2,2,2,0x9eef12affefffffd07,0x9eff12affefffffd06,0x9fff12bffefffffcc6,2,0x9fff13bffefffffcc5,
      0x9fff13fffefffffca5,0x9fff53fffefffffca4,2,2,0x9ecb92effefffffd07,2,2,0x2dc83922ffebffffd0b,0x3dcc3d22ffebffffd08,0x3ddc3d22ffebffffce8,2,2,
      0x3dcc3d66ffebffffcc8,0x3dcc3de6ffebffffcc7,0x3dcc3fe6ffebffffca7,0x3fcc3fe6ffebffffca6,0x3fce3fe6ffebffffc86,2,0x3dcc3d7effebffffcc6,0,2,0x3fe83922ffebffffd08,0x3ff83922ffebffffce8,2,
      0x3fea3b22ffebffffcc8,0x3febbb22ffebffffcc6,2,0x3febfb22ffebffffca6,0x3feffb22ffebffffca5,2,0x3fea3ba2ffebffffcc7,0x3fea3be2ffebffffca7,0x3fea3fe2ffebffffca6,0x3fea3fe6ffebffffc86,2,0x3ffa3922ffebffffcc8,
      2,0x3ffbb922ffebffffcc6,2,0x3ffbf922ffebffffca6,0x3ffff922ffebffffca5,2,0x2decb92affebffffd07,2,0x2dfeb92affebffffcc7,2,2,0x2deef92affebffffcc7,
      0x2deff92affebffffcc6,2,2,0x2decb92effebffffce7,2,0x2dc83daaffebffffd08,0x2dc83deeffebffffcc8,0,0x2dcc3dfeffebffffcc6,2,2,0x2dc83feaffebffffcc8,
      0,0x2fc83feaffebffffcc7,0x2fca3feaffebffffca7,2,0x2dc83daeffebffffce8,0x2dcc3dbeffebffffce6,0x2ddc3dbfffebffffca6,0x2ddd3dbfffebffffca5,2,2,2,0xbc0b1a2ffe3ffffd89,
      0x2bc2b3a2ffe3ffffd29,0x3be2b3a2ffe3ffffd27,0x3ff2b3a2ffe3ffffce7,2,2,0x3bfab3a2ffe3ffffce7,2,2,0x2be3b3a2ffe3ffffd27,0x2bf3f3a3ffe3ffffcc7,0x2bf7f3a3ffe3ffffcc6,2,
      2,0x2bf3f3b3ffe3ffffcc6,0x2bf3f3b7ffe3ffffca6,2,0x2bfbb3a2ffe3ffffce7,2,2,0,0x2fc8b9a2ffe3ffffd09,2,0x3fe8b9a2ffe3ffffd07,0x3ff8b9a2ffe3ffffce7,
      2,0x3ffab9a2ffe3ffffcc7,2,0x3ffbb9a2ffe3ffffcc6,2,2,0x2fc8bdaaffe3ffffd07,0x2fc8bdeeffe3ffffcc7,0,2,0x2fc8bdaeffe3ffffce7,2,
      0xbcaf1a2ffe3ffffd29,0xbcff1a2ffe3ffffd27,0xbdff1a3ffe3ffffce7,2,0xbdff1b3ffe3ffffce6,0xbdff1b7ffe3ffffcc6,2,2,0xbebf1a2ffe3ffffd27,0xbfbf1a3ffe3ffffce7,2,0xbfbf1b3ffe3ffffce6,
      0xbfbf1b7ffe3ffffcc6,2,0x2bfbf1a2ffe3ffffce7,2,0x3bfbf1a2ffe3ffffce6,0x3ffbf1a2ffe3ffffcc6,2,2,0xbc0bbe2ffe3ffffd29,0xbc0bfe2ffe3ffffd28,0xfc0bfe6ffe3ffffce8,2,
      0x1fc4bfe6ffe3ffffce6,0x3fd4bfe6ffe3ffffca6,0x3ff4bfe6ffe3ffffca5,2,2,2,0,0xbc0bfeaffe3ffffd27,0xfc0bfeeffe3ffffce7,2,2,0xbc8bfeeffe3ffffce7,
      2,2,0x5403122ffe7ffffd6d,0xd403122ffefffffd6b,0xd483122ffefffffd4b,0xd6cb12affefffffd47,0xd7cf12effefffffce7,2,0xd7df12effefffffce6,0xd7ff12fffefffffca6,0xf7ff12fffefffffca5,2,
      2,2,0x2d7eb12affefffffce7,2,2,2,0xdeef12affefffffce7,0xdeff12affefffffce6,0xdfff12bffefffffca6,2,0xdfff13bffefffffca5,0xdfff13fffefffffc85,
      0xdfff53fffefffffc84,2,2,2,0xd6cb92effefffffd07,2,2,0x2dc83922ffefffffceb,0x3fe83922ffefffffce8,0x3ff83922ffefffffcc8,2,2,
      2,0x2fc8b9a2ffefffffce8,2,2,2,0x2decb92affefffffce7,2,2,2,0x2decb92effefffffcc7,2,0x2dc83daaffefffffce8,
      2,2,0x2dc83daeffefffffcc8,0x2dcc3dbeffefffffcc6,2,2,0x5443122ffffffffd6a,0x54c3122ffffffffd4a,2,0x5543122ffffffffd4a,2,0x55c7126ffffffffcea,
      2,2,0x55df126ffffffffce8,2,2,0x55c753effffffffce7,0x55c7d3effffffffcc7,2,0x55c753fffffffffcc7,0x55d753fffffffffcc6,0x55f753fffffffffca6,2,
      2,0x1d443522ffe7ffffd69,0x3dcc3d22ffe7ffffce9,0x3fec3d22ffe7ffffce7,2,2,2,2,0x3dcc3daaffe7ffffce7,2,0x3dcc3daeffe7ffffcc7,0x3dcc3dbeffe7ffffcc6,
      2,0x3d543522ffe7ffffd29,0x3f743522ffe7ffffd27,0x3ff63722ffe7ffffcc7,2,2,0x3ff637a2ffe7ffffcc6,2,0x3f7e3522ffe7ffffce7,2,2,2,
      0x1d5c7526ffe7ffffce9,2,2,0x1d5df526ffe7ffffce7,2,2,0x1d5c753effe7ffffce7,0x1d5c7d3effe7ffffcc7,0x1d5c7dbeffe7ffffcc6,2,0x1d5c753fffe7ffffcc7,0x1d5d753fffe7ffffcc6,
      0x1d5f753fffe7ffffca6,2,0x1d443d66ffe7ffffd09,0x1d443deeffe7ffffd07,0x1dc43feeffe7ffffcc7,0x1fc43feeffe7ffffcc6,2,2,0x1d4c3deeffe7ffffce7,2,0x1d443de6ffe7ffffd08,0x1dc43fe6ffe7ffffcc8,
      0x1fc43fe6ffe7ffffcc7,2,0x1fc4bfe6ffe7ffffcc6,2,2,0x1d443d7effe7ffffd07,0x1d4c3d7effe7ffffce7,2,0x1d543d7fffe7ffffcc7,0x1d553d7fffe7ffffcc6,2,2,
      0x5c07162f7e3ffffd4d,0xfc0f1e2f7e3ffffd49,0x2fc2f3e2f7e3ffffce9,0x3fe2f3e2f7e3ffffce7,0x3ff2f3e2f7e3ffffcc7,2,2,0x2fe3f3e2f7e3ffffce7,2,2,0,2,
      0xfcaf1e2f7e3ffffd09,0xfebf1e2f7e3ffffd07,0xffbf1e3f7e3ffffcc7,2,0xffbf1f3f7e3ffffcc6,0xffbf1f7f7e3ffffca6,2,0x2ffbf1e2f7e3ffffcc7,2,2,2,0xfc0fbe2f7e3ffffd09,
      0,0xfc0ffeaf7e3ffffd07,0xfc0ffeef7e3ffffce7,2,0xfc8ffeef7e3ffffcc7,2,2,0x1dc47562f7e3ffffd49,2,0x3dd47562f7e3ffffd09,0x3ff47562f7e3ffffd07,0x3ff67762f7e3ffffcc7,
      2,0x3ff677e2f7e3ffffcc6,0x3ff67fe2f7e3ffffca6,0x3ff67feaf7e3ffffca5,2,0x3ffe7562f7e3ffffcc7,2,2,2,2,0x1dc47d66f7e3ffffd09,0x1dc47deef7e3ffffd07,
      0x1dc47feef7e3ffffce7,0x1fc47feef7e3ffffce6,0x3fc67feef7e3ffffca6,0x3fe67feef7e3ffffca5,2,2,0x1dcc7deef7e3ffffce7,2,0x1dc47d7ef7e3ffffd07,0x1dcc7d7ef7e3ffffce7,2,0x1dd47d7ff7e3ffffcc7,
      0x1dd57d7ff7e3ffffcc6,0x1dd77d7ff7e3ffffca6,2,2,0x5c5f162f7e3ffffd4a,0x5cff162f7e3ffffd0a,0x7eff162f7e3ffffd08,0x27fff162f7e3ffffcc8,2,0x3ffff162f7e3ffffcc6,0,2,
      0x27eff362f7e3ffffcc8,0x3feff362f7e3ffffcc6,0x3ffff362f7e3ffffca6,2,2,0x27eff3e2f7e3ffffcc7,0x27effbe2f7e3ffffca7,2,2,0x5d7f163f7e3ffffcea,0x7f7f163f7e3ffffce8,2,
      2,2,0x5d7f173f7e3ffffce9,0x5d7f177f7e3ffffcc9,0x5d7f57ff7e3ffffcc7,2,0x5d7fd7ff7e3ffffca7,0xdd7fdfff7e3ffffca5,0xdd7fffff7e3ffffc85,0xfd7fffff7e3ffffc84,0x2fd7fffff7e3ffffc64,2,
      2,2,0x5c075e2f7e3ffffd4b,0x5c07fe2f7e3ffffd0b,0x7c07fe2f7e3ffffd0a,0x27c27fe2f7e3ffffcca,0x3fe27fe2f7e3ffffcc7,0x3ff27fe2f7e3ffffca7,2,2,2,0x27e3ffe2f7e3ffffcc7,
      2,0x27ebffe2f7e3ffffca7,2,2,0xdc07feaf7e3ffffd09,0xdc87feef7e3ffffcc9,0xdcc7ffef7e3ffffcc7,2,2,2,2,0x5c07de6f7e3ffffd0b,
      0xdc07deef7e3ffffd09,0xdc87deef7e3ffffce9,2,2,0x5c47dfef7e3ffffd08,0x5cc7dfef7e3ffffce8,2,0x5d47dfff7e3ffffcc8,0x5d57dfff7e3ffffcc7,0x5d77dfff7e3ffffca7,2,2,
      2
    ] = some [] := by decide +kernel

private theorem chunk_16 :
    checkFlat 19 18 false 0x400c48bcd8fffff 14 16 5 [
      0x1013122f373ffffdce,0x1113122f377ffffd8e,0x1153122f77fffffd8b,0x11d3122ff7fffffd4b,0x91d3122ffffffffd49,0x99d3122ffffffffd29,2,0x2d9d3922ffffffffcc9,0x3ddd3d22ffffffffcc6,0,2,2,
      0x3fbd3922ffffffffcc6,0,2,0x3fbf3922ffffffffca6,0x3fbfb922ffffffffca5,0x3fbff922ffffffffc85,0x3ffff922ffffffffc84,0x3ffff962ffffffffc64,2,2,0x2d9d3daaffffffffcc6,2,
      2,0x2d9d3daeffffffffca6,0x2d9d3dbeffffffffca5,2,0x93db12aff7fffffd47,0x293fb12aff7fffffd07,0x2b3fb12aff7fffffd06,0x2bbfb32aff7fffffcc6,2,0x2bbfb3aaff7fffffcc5,0x2bbfbbeaff7fffffc85,2,
      0x2bbfbfeaff7fffffc84,2,2,0x9bff12aff7fffffce7,0x9fff12aff7fffffce6,0xdfff16aff7fffffca6,2,2,0xbbff12aff7fffffce6,0x2bbff32aff7fffffca6,0x3bbff32aff7fffffca5,0x3fbff32aff7fffffc85,
      2,0x2bbff3aaff7fffffca5,2,2,0x2dbdb92aff7fffffcc7,2,2,2,2,0x93db92eff7fffffd07,2,2,
      0x5153122ff7fffffd4b,0xd153122ffffffffd49,0xd953122ffffffffd29,2,0x2d9d3922ffffffffcc9,0x3fbd3922ffffffffcc6,0,2,0x3fbf3922ffffffffca6,0x3fbfb922ffffffffca5,0x3fbff922ffffffffc85,0x3ffff922ffffffffc84,
      0x3ffff962ffffffffc64,2,2,0x2dbdb92affffffffcc6,0x2dbfb92affffffffca6,0x2fbfb92affffffffca5,0x2fbfbb2affffffffc85,0x2fbfbbaaffffffffc84,0x2fbfbbeaffffffffc64,2,2,0x2dbdb92effffffffca6,
      2,0x2d9d3daaffffffffcc6,2,2,0x2d9d3daeffffffffca6,0x2d9d3dbeffffffffca5,2,0x1d553522ff7fffffd47,0x3ddd3d22ff7fffffcc7,2,2,2,
      2,0x3d553522ff7fffffd27,2,0x1dd57562ff7fffffce7,2,0x1dd5f562ff7fffffce6,0x1ddff562ff7fffffca6,2,2,0x1dd575e2ff7fffffce6,0x1dd57fe2ff7fffffca6,0x1fd57fe2ff7fffffca5,
      2,0x1dd57feaff7fffffca5,2,0x1d553d66ff7fffffce7,2,0x1d553de6ff7fffffce6,0x1dd53fe6ff7fffffca6,0x1fd53fe6ff7fffffca5,2,2,2,0x51d7126f77fffffd0b,
      0xd3df12ef77fffffd07,0x2d3ff12ef77fffffcc7,0x2f3ff12ef77fffffcc6,2,2,0xdbff12ef77fffffcc7,0xfbff12ef77fffffcc6,2,2,2,0xd3df92ef77fffffce7,2,
      0x55df126f77fffffd09,0x5dff126f77fffffcc9,0x7fff126f77fffffcc7,0x27fff126f77fffffca7,0x3ffff126f77fffffca5,0,2,2,2,0x5ddf166f77fffffcc9,2,0x5ddf5e6f77fffffcc7,
      2,0x5ddfde6f77fffffca7,0xdddfdeef77fffffca5,0,2,0x1d5d7526f77fffffd07,2,0x3d5d7526f77fffffce7,2,0x1ddd7566f77fffffcc7,2,0x1ddd75e6f77fffffcc6,
      2,0x1d5d7d66f77fffffcc7,2,0x1d5d7de6f77fffffcc6,2,0x51d753ef77fffffd08,0x51d7d3ef77fffffce8,0xd1d7dbef77fffffce6,2,2,2,0x51d7d7ef77fffffcc8,
      0xd1d7dfef77fffffcc6,2,2,0x55d7dfef77fffffcc6,2,0x5dd7dfef77fffffca6,2,0x11353132f377ffffd8a,0x313f3132f377ffffd2a,2,0x333fb132f377ffffd28,0x33bff132f377ffffce8,
      0x33fff132f377ffffce7,0x37fff172f377ffffca7,2,0x37fff5f2f377ffffca5,2,2,2,0x33bfb332f377ffffce8,2,0x33bfb3b2f377ffffce7,0x33bfbbf2f377ffffca7,0x33ffbff2f377ffffca5,
      2,2,2,0x3b3f3132f377ffffd28,2,0x3bbf3332f377ffffce8,2,0x3bbf33b2f377ffffce7,0x3bbf3bf2f377ffffca7,0x3bff3ff2f377ffffca5,2,2,
      0x3bbf3ffaf377ffffca5,2,2,0x153d7136f377ffffd0a,2,0x157df136f377ffffd08,0x15fff136f377ffffcc8,0x17fff136f377ffffcc7,2,2,0x15fdf176f377ffffcc8,2,
      0x15fdf5f6f377ffffcc6,2,0x15fdfdf6f377ffffca6,2,2,0x153d753ef377ffffd08,0x153d7d3ef377ffffce8,0x1d3d7dbef377ffffce6,2,2,0x153d7d7ef377ffffcc8,0x1d3d7dfef377ffffcc6,
      2,2,0x157d7dfef377ffffcc6,2,0x15fd7dfef377ffffca6,2,0x35353132f377ffffd4a,0x3f353132f377ffffd48,0x3fbd3932fb77ffffcc8,2,2,2,
      2,0x3fb73332f377ffffce8,2,0x3fb7b332f377ffffce7,0x3fbff332f377ffffca7,0x3ffff332f377ffffca6,0x3ffff372f377ffffc86,0x3ffff7f2f377ffffc84,0x3ffffff2f377ffffc64,0x3ffffffaf377ffffc63,2,2,
      0x3fbff33af37fffffca5,2,0x3fbff33afb7fffffc85,2,0x3fb733b2f377ffffce7,0x3fb73bf2f377ffffca7,0x3ff73ff2f377ffffca5,0x3ff73ff6f377ffffc85,0x3ff73ffef377ffffc84,0x3fff3ffef377ffffc64,2,0x3ff77ff2f377ffffc85,
      0x3ff7fff2f377ffffc84,0x3ffffff2f377ffffc64,2,0x3fb73ffaf377ffffca5,2,2,2,0x11353137f377ffffd4a,0x1135353ff377ffffd48,0x113d3d3ff377ffffd08,0x193d3dbff377ffffd06,0x19bd3ffff377ffffca6,
      0x19fd3ffff377ffffca5,2,0x1bbd3ffff377ffffca5,2,2,2,2,0x15353d7ff377ffffce8,0x1d353dfff377ffffce6,0x1db53ffff377ffffca6,0x1fb53ffff377ffffca5,2,
      2,2,0x15753dfff377ffffce6,0x15f53ffff377ffffca6,0x17f53ffff377ffffca5,2,2,0x15f57dfff377ffffca6,2,0x15f5fdfff377ffffca5,2,2,
      0,0x1137123f373ffffd4e,0x333f123f373ffffd4b,0x3bbf123f373ffffd0b,0xbbff12bf37bffffd07,2,2,0xbbff92ff37bffffcc7,2,2,0xbbff12bfb7fffffcc7,0xbbff12bff7fffffcc6,
      0xfbff12bff7fffffca6,2,2,0xbfbf1a3f3f3ffffd07,0xffbf1e3f3f3ffffcc7,2,0xffbf5e3f3f3ffffcc6,2,2,2,0xbfbf1a3fbf3ffffce7,2,
      0x233bf123f373ffffd0b,0x2b3ff12bf37bffffd07,2,2,0x2b3ff92ff37bffffcc7,2,2,0x2b3ff12bfb7fffffcc7,0x2b3ff12bff7fffffcc6,0x2f3ff12bff7fffffca6,2,2,
      0x3b3bf123f373ffffd09,0x3f3bf123f373ffffce9,2,2,0x23b3f323f373ffffceb,0x2bf3f3a3f3f3ffffce7,2,2,2,0x2bf3f3a3fbf3ffffcc7,2,0x3bb3f323f373ffffce9,
      0x3fb3f323f373ffffcc9,2,2,0x23b3f3a3f373ffffcea,2,0x157f123f373ffffd4b,0x1dff123f373ffffd0b,0x9fff12bf37bffffd07,0x29fff12bf37bffffce7,2,2,0x9fff92ff37bffffcc7,
      2,2,0x9fff12bfb7fffffcc7,0x9fff12bff7fffffcc6,0xdfff12bff7fffffca6,2,2,0xbdff1a3f3f3ffffd07,0x2bdff3a3f3f3ffffcc7,2,0,2,
      2,0xbdff1a3fbf3ffffce7,2,2,0x5d7f163f373ffffceb,0xfd7f1e3f3f3ffffce7,2,2,2,0xfd7f1e3fbf3ffffcc7,2,0x1dd7f563f773ffffce7,
      2,0x3dd7f563f773ffffcc7,2,2,2,0x5d7f5e3f373ffffce9,2,2,0x11377133f373ffffd4a,0x313f7133f373ffffd0a,2,0x3b3f7133f373ffffd08,
      2,0x3bbf7333f373ffffcc8,2,0x3bbf73b3f373ffffcc7,2,2,0x35377133f373ffffd0a,0x3f377133f373ffffd08,2,0x3fb77333f373ffffcc8,2,0x3fb773b3f373ffffcc7,
      2,2,0x11377137f373ffffd2a,0x1137753ff373ffffd28,0x113f7d3ff373ffffce8,0x193f7dbff373ffffce6,2,2,2,0x15377d7ff373ffffcc8,0x1d377dfff373ffffcc6,2,
      2,0x15777dfff373ffffcc6,2,0x15f77dfff373ffffca6,2,2,0x1137133f373ffffd4d,0x1137137f373ffffd2d,0x117753ff373ffffd2a,0x11f7d3ff373ffffcea,0x91f7dbff373ffffce8,2,
      2,0x93ffd3ff37bffffce6,0x293ffd3ff37bffffcc6,2,0x9bffd3ff37bffffcc6,2,2,0x93ffd3ffb7fffffca6,0x93ffd3fff7fffffca5,0xd3ffd3fff7fffffc85,2,2,
      0x5177d7ff373ffffcca,0xd177dfff373ffffcc8,2,2,0x5577dfff373ffffcc8,2,0x5d77dfff373ffffca8,2,0x1d577d7ff773ffffcc6,2,0x3d577d7ff773ffffca6,2,
      0x1dd77d7ff773ffffca6,2,2,0x51f753ff377ffffcca,0xd3ff53ff37fffffcc6,0x2d3ff53ff37fffffca6,2,0xdbff53ff37fffffca6,2,2,0xd3ff53ffb7fffffca6,2,
      0x1d5f753ff777ffffcc6,2,0x3d5f753ff777ffffca6,2,2,0x1d5f753fff77ffffca6,2,0x51f753ff77fffffcc8,0x51f753fff7fffffca8,0xd1f753fffffffffca6,0xd9f753fffffffffc86,2,
      2,0x51f753fff7fffffca8,0xd1f753fffffffffca6,0xd9f753fffffffffc86,2,2
    ] = some [] := by decide +kernel

private theorem chunk_17 :
    checkFlat 19 58 false 0x400c48bcd8fffff 14 16 6 [
      0x13413122f363ffffdcc,0x33c33322f363ffffd4c,0x3bc3b3a2f3e3ffffd48,2,0x3bcbf3a2f3e3ffffd08,0x3bcff3a2f3e3ffffd07,2,2,0x3bc3bbe2f3e3ffffd08,0x3bc3bfe2f3e3ffffd07,0x3fc3bfe6f3e3ffffcc7,2,
      2,2,0x3bc3b3a2fbe3ffffd28,2,0x3be33322f363ffffd4a,2,0x3bfb3322f363ffffd0a,0x3bff3332f373ffffd07,2,0x3bff3337f373ffffcc7,2,0,
      0x3bff3332f377ffffce7,2,2,0x33e3b322f363ffffd4a,0x33ebf322f363ffffd0a,0x33eff322f363ffffd09,2,2,0x33fbb322f363ffffd0a,0x33ffb332f373ffffd07,2,0x33ffb337f373ffffcc7,
      2,0,0x33ffb332f377ffffce7,2,2,0x33c333a2f363ffffd4b,0x33c33be2f363ffffd0b,0x33c33fe2f363ffffd0a,0x37c33fe6f363ffffcca,0x37c73ffef363ffffcc7,0x37cf3ffef363ffffca7,2,
      2,2,0x3fc73fe6f763ffffcc7,2,2,2,0x3bc33feaf363ffffd08,0x3fc33feef363ffffcc8,0x3fc73ffef363ffffcc6,2,2,0x3fc73feef763ffffcc6,
      2,2,0x3bcb3feef363ffffcc8,0x3bcf3ffef363ffffcc6,2,2,2,2,0x17c17162f363ffffd4c,0x1fc1f1e2f3e3ffffd48,2,0x1fcbf1e2f3e3ffffd08,
      0x1febf1e2f3e3ffffd07,0x3ffbf1e2f3e3ffffcc7,2,0,2,0x1fc1fbe2f3e3ffffd08,0,2,0x1fc1f1e2fbe3ffffd28,2,0x1fc57562f763ffffd48,2,
      2,0x1fc57d66f763ffffd08,2,2,0x1fc57562ff67ffffd08,2,2,0x17c5f162f363ffffd4a,0x17cff162f363ffffd0a,0x17eff162f363ffffd09,0x37fff162f363ffffcc9,0x37fff172f373ffffcc7,
      2,0x37fff172f377ffffca7,0x37fff172f77fffffca5,0x37fff172ff7fffffc85,2,0x37fff172ff7fffffc85,2,0x3ffff162f363ffffcc8,2,2,2,0x17c175e2f363ffffd4a,
      0x17c17fe2f363ffffd0a,0,0x1fc17feaf363ffffd08,0x1fc97feef363ffffcc8,0x1fcd7ffef363ffffcc6,2,2,2,2,0x17c17de6f363ffffd0a,0x1fc17deef363ffffd08,0x1fc97deef363ffffce8,
      2,2,0x17c57dfef363ffffd07,0x17cd7dfef363ffffce7,2,0x17d57dfff363ffffcc7,0,2,2,0x37513122f363ffffd6c,0x3f713122f363ffffd6a,0x3ff93922fb63ffffcea,
      0x3ff9b9a2fbe3ffffce7,2,2,0,2,0x3ff93daafb63ffffce7,2,2,0x3ff93daefb63ffffcc7,2,0x3ff93922ffebffffce7,0x3ff93922ffefffffcc7,
      2,0,0x3ff93922ffefffffcc7,2,0x3f7b3122f363ffffd2a,2,0x3f7bb122f363ffffd29,0x3ffbf122f363ffffce9,0x3ffff122f363ffffce8,0x3ffff126f367ffffca8,0x3ffff53ef367ffffca5,0x3ffffd3ef367ffffc85,
      0x3ffffdbef367ffffc84,2,2,2,0x3ffff126f77fffffca5,0x3ffff126ff7fffffc85,2,0,0x3ffff126ff7fffffc85,2,0x3ffbf1a2f3e3ffffce7,2,
      0x3ffbf1a2fbe3ffffcc7,0x3ffbf1a2ffebffffcc5,0x3ffbf1a2ffefffffca5,2,0x3ffbf1a2ffefffffca5,2,0x3f553522f763ffffd68,0x3fdd3d22ff63ffffce8,2,2,2,2,
      0x3f5d7526f767ffffce8,2,0x3f5df526f767ffffce7,2,2,2,0x3f553d66f763ffffd08,2,0x3f553de6f763ffffd07,0x3fd53fe6f763ffffcc7,0,2,
      2,0x3f553522ff67ffffd28,2,2,0x37753132f373ffffd68,0x377f3132f373ffffd28,2,0x377fb132f373ffffd27,0x37fff132f373ffffce7,0,2,0x377d7136f377ffffce8,
      2,0x377df136f377ffffce7,2,2,2,0x37753137f373ffffd28,2,0,0x37753132f377ffffd48,2,0x13537123f363ffffd4c,0x1373f123f363ffffd4a,
      0x13fbf123f363ffffd0a,2,0x1bfbf1a3f3e3ffffd07,2,2,0x1bfbf1a3fbe3ffffce7,2,0x337bf123f363ffffd0a,2,0x3b7bf123f363ffffd09,2,0x1357f123f363ffffd4a,
      0x13dff123f363ffffd0a,2,0x1bdff1a3f3e3ffffd07,2,2,0x1bdff1a3fbe3ffffce7,2,2,0x13777133f373ffffd48,0x337f7133f373ffffd08,2,0x3b7f7133f373ffffd07,
      2,2,0x13777137f373ffffd28,2,0x13777133f377ffffd28,2,0x13537133f363ffffd4b,0x13537137f363ffffd2b,0x1357753ff363ffffd28,0x135f7d3ff363ffffce8,0x1b5f7dbff363ffffce6,2,
      2,2,0x17577d7ff363ffffcc8,0x1f577dfff363ffffcc6,2,2,0x17577dfff363ffffcc7,2,0x1f577d7ff763ffffcc6,2,2,0x175f753ff367ffffcc8,
      2,0x1f5f753ff767ffffcc6,2,0x1f5f753fff67ffffca6,2,2
    ] = some [] := by decide +kernel

private theorem chunk_18 :
    checkFlat 20 28 true 0x4000c08bd4cbffff 18 14 5 [
      0x14003022fd76ffffdce,0x1c003022fdfeffffdcb,0x1c803022fffeffffd8b,0x1e803022fffeffffd8a,0x3f823222fffeffffd0a,0x3fc33322fffeffffd07,0x3fc37362fffeffffcc7,2,2,2,0x3fc33363fffeffffcc7,2,
      0x3fc33373fffeffffcc6,2,0x3fa23222fffeffffd09,0x3fba3222fffeffffcc9,0x3fbf3232fffeffffcc6,2,2,2,0x3fbeb22afffeffffcc6,2,0x3fbef22afffeffffca6,2,
      2,0x3fa3b222fffeffffd07,2,0x3fabf222fffeffffcc7,2,2,0x3fbbb222fffeffffcc7,2,2,0x3f8233a2fffeffffd08,0x3f8233e3fffeffffcc8,0x3fc237e3fffeffffcc6,
      2,0x3fc277e3fffeffffca6,2,0x3f8333f3fffeffffcc6,2,2,0x3f823be2fffeffffcc8,0x3fc23fe2fffeffffcc6,0x3fc23fe6fffeffffca6,2,0x3fc27fe2fffeffffca6,2,
      0x3f823feafffeffffcc6,0x3f823feefffeffffca6,2,2,2,0x1c083022fdfeffffdab,2,0x3c883822fdfeffffd4b,0x3ea83822fdfeffffd49,2,0x3eba3822fdfeffffd09,2,
      0x3ebbb822fdfeffffd07,2,0x3ebbf822fdfeffffce7,2,2,2,0x3c883caafdfeffffd48,0x3c883ceefdfeffffd08,2,2,0x3c883eeafdfeffffd08,2,
      2,0x3c883caefdfeffffd28,2,0x14403022fdf6ffffdcc,0x14c03022fff6ffffd8c,0x16c03022fff6ffffd8b,0x37c23222fff6ffffd0b,0x37c33322fff6ffffd09,2,0x37c33363fff6ffffcc9,0x37c337e3fff6ffffcc7,0x37c33fe3fff6ffffca7,
      0x3fc33febfff6ffffca5,2,0x3fcb3febfff6ffffc85,2,2,0x37c33373fff6ffffcc8,2,0x3fe23222fff6ffffd09,0x3fea3a22fff6ffffcc9,2,0x3fea3eaafff6ffffcc6,2,
      0x3fea3eeafff6ffffca6,0x3fea3feafff6ffffca5,0x3fea3febfff6ffffc85,2,0x3fea3eaefff6ffffca6,2,0x3ffa3222fff6ffffcc9,0x3fff3232fff6ffffcc6,2,2,2,2,
      0x37e3b222fff6ffffd08,2,0x37ebf222fff6ffffcc8,0x37eff222fff6ffffcc7,2,2,0x37fbb222fff6ffffcc8,0x37ffb232fff6ffffcc6,2,2,2,0x37c233a2fff6ffffd09,
      0x37c233e3fff6ffffcc9,0x37c237e3fff6ffffcc8,2,0x37c333f3fff6ffffcc7,2,2,0x37c23be2fff6ffffcc9,0x37c23fe2fff6ffffcc8,0x37c23fe6fff6ffffca8,0x37c63ffefff6ffffca5,0x37ce3ffefff6ffffc85,2,
      2,2,0x3fc23feafff6ffffcc6,0x3fc23feefff6ffffca6,2,2,0x3fca3feafff6ffffca6,2,0x1ec0b0a2fff6ffffd88,0x3fc2b2a2fff6ffffd08,2,0x3fe2b2a2fff6ffffd07,
      0x3ffab2a2fff6ffffcc7,2,2,2,0x3fc2b3a2fff6ffffd07,0x3fc2b3e3fff6ffffcc7,0x3fc2b7e3fff6ffffcc6,2,2,0x3ec8b8a2fff6ffffd28,0x3ee8b8a2fff6ffffd27,0x3efab8a2fff6ffffce7,
      2,0x3efbb8a2fff6ffffce6,2,2,2,0x1ecaf0a2fff6ffffd28,2,2,2,0x1ec0bae2fff6ffffd28,2,0x1ec0bbe2fff6ffffd27,
      0x1fc0bbe3fff6ffffce7,2,0x1fc1bbe3fff6ffffce6,2,2,0x15c07062fdf6ffffd4c,0x1fc0f0e2fdf6ffffd48,2,0x3fc8f8e2fdf6ffffce8,0x3fe8f8e2fdf6ffffce7,2,2,
      2,0x1fcaf0e2fdf6ffffd08,2,2,0x1fc0fae2fdf6ffffd08,0x1fc0fbe2fdf6ffffd07,0x1fc0fbe3fdf6ffffce7,2,2,0x17c17162fdf6ffffd49,2,2,
      0x17c17363fdf6ffffd09,0x17c173e3fdf6ffffd08,0x17c17be3fdf6ffffce8,2,0x17c17373fdf6ffffd08,0x17d17377fdf6ffffcc8,2,0x17f57377fdf6ffffcc6,2,0x17fd7377fdf6ffffca6,2,0x15c5f062fdf6ffffd49,
      0x15cff062fdf6ffffd09,0x17eff062fdf6ffffd07,0x37fff062fdf6ffffcc7,0x37fff072fdf6ffffcc6,2,0x3ffff062fdf6ffffcc6,0x3ffff862fdf6ffffca6,2,2,2,2,0x15ddf066fdf6ffffce9,
      2,0x15fdf076fdf6ffffce7,2,0x15fdf077fdf6ffffcc7,0x15fdf177fdf6ffffcc6,0x15fdf377fdf6ffffca6,2,2,0x15c075e2fdf6ffffd49,0x15c07fe2fdf6ffffd09,0x17c07fe2fdf6ffffd08,2,
      0x1dc07feafdf6ffffd07,0x1dc87feefdf6ffffcc7,2,2,0x3dc87feafdf6ffffcc7,2,2,0x15c077e3fdf6ffffd09,0x17c077e3fdf6ffffd08,2,0x15c177f3fdf6ffffd07,0x15d177f7fdf6ffffcc7,
      2,2,2,0x15c07de6fdf6ffffd09,0x1dc07deefdf6ffffd07,0x1dc87deefdf6ffffce7,2,0x3dc87deefdf6ffffcc7,2,2,2,0x14043022fd7effffdcc,
      0x140c3022fd7effffdac,0x1c2cb02afd7effffda8,0x3c3eb02afd7effffd48,2,2,0x3e3eb02afd7effffd47,0x3fbeb22aff7effffcc7,2,2,2,2,0x1caef02afd7effffd48,
      2,2,2,0x3cacb82afd7effffd48,0x3eacb82afd7effffd47,0x3faeba2aff7effffcc7,2,0x3fafba2aff7effffcc6,2,2,2,2,
      2,0x1c2cb82efd7effffd68,2,2,0x141c7026fd7effffd4c,0x1c3cf02efd7effffd48,0x3c3ef02efd7effffd08,2,0x3e3ef02efd7effffd07,2,0x1cbef02efd7effffd08,2,
      2,0x3cbcf82efd7effffce8,0x3ebcf82efd7effffce7,2,2,2,0x1c3cf82efd7effffd28,2,0x143d7036fd7effffd49,0x343f7036fd7effffd09,0x363ff036fd7effffd07,0x36bff036fd7effffce7,
      2,2,0x3e3f7036fd7effffd07,0x3ebf7836fd7effffcc7,2,2,2,2,0x143d7037fd7effffd29,0x143d7137fd7effffd28,0x153d7377fd7effffcc8,0x173d73f7fd7effffcc6,
      2,2,2,0x177d7377fd7effffcc6,2,0x17fd7377fd7effffca6,2,0x145df026fd7effffd49,0x14dff026fd7effffd09,0x16fff026fd7effffd07,0x36fff026fd7effffce7,0x3efff026fd7effffce6,
      0x3efff826fd7effffcc6,2,2,2,2,0x15ddf066fd7effffce9,2,0x17ddf166fd7effffce7,2,2,2,0x141c743efd7effffd49,
      0x141c7c3efd7effffd29,0x1c1c7cbefd7effffd27,0x1c9c7efefd7effffcc7,2,2,2,0x3c9c7cbefd7effffce7,2,2,0x141c743ffd7effffd29,0x141d753ffd7effffd27,0x151d777ffd7effffcc7,
      2,2,2,0x151f753ffd7fffffcc7,2,2,0,0x141c7c7efd7effffd09,0x1c1c7cfefd7effffd07,0x1c9c7efefd7effffcc7,2,2,
      0x3c9c7cfefd7effffcc7,2,2,2,0x1c443422fd76ffffdca,0x3ccc3c22fd76ffffd4a,0x3eec3c22fd76ffffd48,2,0x3efe3c22fd76ffffd08,2,2,2,
      2,0x3ccc3caafd76ffffd48,0x3ccc3eeafd76ffffd08,0x3ccc3feafd76ffffd07,0x3dcc3febfd76ffffcc7,2,2,2,0x3ccc3caefd76ffffd28,0x3ccc3cbefd76ffffd27,0x3cdc3cbffd76ffffce7,2,
      2,0x1dc47462fd76ffffd4a,2,2,0x1dc5f462fd76ffffd48,0x1dcff462fd76ffffd08,2,2,2,0x1dc475e2fd76ffffd48,0x1dc47fe2fd76ffffd08,0x1fc47fe2fd76ffffd07,
      2,0x1dc47feafd76ffffd07,0x1dcc7feefd76ffffcc7,0x1dcc7ffefd76ffffcc6,2,2,0x1dc477e3fd76ffffd08,0x1fc477e3fd76ffffd07,2,2,0x1c5c7426fd76ffffd4a,2,
      2,0x1c5df426fd76ffffd48,0x1cdff426fd76ffffd08,2,2,2,0x1c5c743efd76ffffd48,0x1c5c7c3efd76ffffd28,0x1c5c7cbefd76ffffd27,0x1cdc7efefd76ffffcc7,0x1cdc7ffefd76ffffcc6,2,
      2,2,0x1c5c743ffd76ffffd28,2,0x1c443c66fd76ffffd6a,0x1c443ceefd76ffffd68,0x1cc43eeefd76ffffd28,2,2,0x1c4c3ceefd76ffffd48,2,0x1c443de6fd76ffffd68,
      0x1cc43fe6fd76ffffd28,0x1ec43fe6fd76ffffd27,2,2,0x1d443fe7fd76ffffd08,0x1f443fe7fd76ffffd07,2,2,2,0x1c443c7efd76ffffd68,0x1c4c3c7efd76ffffd48,2,
      0x1c543c7ffd76ffffd28,2,2
    ] = some [] := by decide +kernel

private theorem chunk_19 :
    checkFlat 20 26 true 0x4000c08bd4cbffff 18 14 5 [
      0x11003022f773ffffdce,0x13003022f7f3ffffdcc,0x13803022fff3ffffd8c,0x1b803022fffbffffd8a,0x1b883022ffffffffd4a,0x1b8c3022ffffffffd49,0x1f9c7026ffffffffcc9,0x1fbd7036ffffffffcc6,2,2,0x1fbd7037ffffffffca6,0x1fbd7137ffffffffca5,
      2,0x1fddf026ffffffffcc6,0x1fdff026ffffffffca6,0x1ffff026ffffffffca5,2,2,0x1fddf066ffffffffca6,2,0x1fdc7426ffffffffcc7,0x1fdc7466ffffffffca7,0x1fdc75e6ffffffffca5,2,
      2,2,0x1f9c743effffffffcc6,0x1f9c7c3effffffffca6,0x1f9c7cbeffffffffca5,2,0x1f9c743fffffffffca6,2,2,2,0x3f883822fffbffffd0a,0x3fcc3c22fffbffffd07,
      0x3fcc7c62fffbffffcc7,2,2,2,0x3fcc3c66fffbffffcc7,2,2,0x3fa83822fffbffffd09,0x3fba3822fffbffffcc9,0x3fbf3832fffbffffcc6,2,2,
      2,0x3fbbb822fffbffffcc7,2,0x3fbbf822fffbffffca7,0x3ffff822fffbffffca5,2,0x3ffff862fffbffffc85,2,2,0x3f883caafffbffffd07,0x3f883ceefffbffffcc7,2,
      2,0x3f883eeafffbffffcc7,2,0x3f883feafffbffffcc6,0x3f883febfffbffffca6,2,0x3f883caefffbffffce7,2,0x1bc0b0a2fff3ffffd88,0x1fc0f0e2fff3ffffd28,2,2,
      2,0x3fc8b8a2fff3ffffd08,2,0x3fe8b8a2fff3ffffd07,0x3ffab8a2fff3ffffcc7,2,0x3ffbb8a2fff3ffffcc6,2,2,2,0x1bcaf0a2fff3ffffd28,2,
      2,2,0x1bc0bae2fff3ffffd28,2,0x1bc0bbe2fff3ffffd27,0x1bc0bbe3fff3ffffd07,2,2,0x33823222f7f3ffffd4c,0x3bc2b2a2f7f3ffffd48,0x3fc2f2e2f7f3ffffce8,2,
      2,2,2,0x3bcaf2a2f7f3ffffd08,2,2,0x3bc2bae2f7f3ffffd08,2,2,0x3ba23222f7f3ffffd4a,2,0x3bba3222f7f3ffffd0a,
      0x3bbf3232f7f3ffffd07,2,0x3bbf7233f7f3ffffcc7,2,0x3bbf7333f7f3ffffcc6,0x3bbf7373f7f3ffffca6,2,0x3bbf3237f7f3ffffcc7,2,0x3bbf3337f7f3ffffcc6,0x3bbf3377f7f3ffffca6,2,
      2,0x33a3b222f7f3ffffd49,0x33b3f223f7f3ffffce9,0x33f7f223f7f3ffffce7,2,2,0x33b7f233f7f3ffffce7,2,0x33b7f237f7f3ffffcc7,2,0x33b3f333f7f3ffffce7,0x33b3f337f7f3ffffcc7,
      2,0x33b3f373f7f3ffffcc7,2,0x33abf222f7f3ffffd09,0x33eff222f7f3ffffd07,2,0x37eff262f7f3ffffcc7,2,2,2,0x33bbb222f7f3ffffd09,0x33bfb232f7f3ffffd07,
      2,0x33bfb237f7f3ffffcc7,2,0x33bfb337f7f3ffffcc6,0x33bfb377f7f3ffffca6,2,2,0x338233a2f7f3ffffd4a,0x338233e3f7f3ffffd0a,0x33c237e3f7f3ffffd08,2,0x37c277e3f7f3ffffcc8,
      0x3fc677e3f7f3ffffcc6,2,2,2,0x338333f3f7f3ffffd08,0x339333f7f7f3ffffcc8,2,0x33b733f7f7f3ffffcc6,0x33bf33f7f7f3ffffca6,2,2,0x339373f3f7f3ffffcc8,
      2,0x33b773f3f7f3ffffcc6,0x33bf73f3f7f3ffffca6,2,2,0x33823be2f7f3ffffd0a,0x33c23fe2f7f3ffffd08,0x37c23fe6f7f3ffffcc8,2,0x3fc63fe6f7f3ffffcc6,2,2,
      0x37c27fe2f7f3ffffcc8,0x3fc67fe2f7f3ffffcc6,2,2,2,0x3b823feaf7f3ffffd07,0x3f823feef7f3ffffcc7,2,2,0x3b8a3feef7f3ffffcc7,2,2,
      2,0x11403022f7f3ffffdcc,0x11c03022fff3ffffd8c,0x19c03022fffbffffd8a,0x19c83022ffffffffd4a,0x19cc3022ffffffffd49,0x1ddc7026ffffffffcc9,0x1dfd7036ffffffffcc6,2,2,0x1dfd7037ffffffffca6,0x1dfd7137ffffffffca5,
      2,0x1dddf026ffffffffcc7,0x1ddff026ffffffffca7,0x1ffff026ffffffffca5,2,2,2,0x1ddc7426ffffffffcc8,2,0x1ddc743effffffffcc6,0x1ddc7c3effffffffca6,0x1ddc7cbeffffffffca5,
      2,0x1ddc743fffffffffca6,2,2,2,0x3dc83822fffbffffd0a,0x3dcc3c22fffbffffd08,2,0x3dcc3c66fffbffffcc8,0x3dcc3de6fffbffffcc6,0x3dcc3fe6fffbffffca6,0x3fcc3fe6fffbffffca5,
      0x3fce3fe6fffbffffc85,2,2,0x3dcc3c7efffbffffcc6,0,2,0x3fe83822fffbffffd08,0x3fea3a22fffbffffcc8,0x3febba22fffbffffcc6,2,0x3febfa22fffbffffca6,0x3feffa22fffbffffca5,
      2,0x3fea3ba2fffbffffcc6,2,0x3fea3be2fffbffffca6,0x3fea3fe2fffbffffca5,0x3fea3fe6fffbffffc85,2,0x3ffa3822fffbffffcc8,2,0x3ffbb822fffbffffcc6,2,0x3ffbf822fffbffffca6,
      0x3ffff822fffbffffca5,2,2,0x3dc83caafffbffffd07,0x3dc83ceefffbffffcc7,0x3dc83deefffbffffcc6,2,2,0x3dc83eeafffbffffcc7,0x3dc83feafffbffffcc6,0x3dc83febfffbffffca6,2,
      2,0x3dc83caefffbffffce7,2,0x1bc0b0a2fff3ffffd88,0x3bc2b2a2fff3ffffd28,0x3be2b2a2fff3ffffd27,0x3bfab2a2fff3ffffce7,2,2,2,0x3bc2b3a2fff3ffffd27,0x3bc2b3e3fff3ffffce7,
      0x3bc2b7e3fff3ffffce6,2,2,0x3fc8b8a2fff3ffffd08,2,0x3fe8b8a2fff3ffffd07,0x3ffab8a2fff3ffffcc7,2,0x3ffbb8a2fff3ffffcc6,2,2,2,
      0x1bcaf0a2fff3ffffd28,2,2,2,0x1bc0bae2fff3ffffd28,2,0x1bc0bbe2fff3ffffd27,0x1bc0bbe3fff3ffffd07,2,2,0x15c07062f7f3ffffd4c,0x1fc0f0e2f7f3ffffd48,
      0x3fc2f2e2f7f3ffffce8,0x3fe2f2e2f7f3ffffce7,2,2,0x3fc2f3e2f7f3ffffce7,0x3fc2f3e3f7f3ffffcc7,2,2,0x1fcaf0e2f7f3ffffd08,2,2,0x1fc0fae2f7f3ffffd08,
      0x1fc0fbe2f7f3ffffd07,0x1fc0fbe3f7f3ffffce7,2,2,0x1dc47462f7f3ffffd49,2,2,0x1dc47c66f7f3ffffd09,0x1dc47ceef7f3ffffd07,0x1dc47eeef7f3ffffce7,2,0x1dcc7ceef7f3ffffce7,
      2,0x1dc47c7ef7f3ffffd07,0x1dcc7c7ef7f3ffffce7,2,0x1dd47c7ff7f3ffffcc7,2,2,0x15c5f062f7f3ffffd49,0x15cff062f7f3ffffd09,0x17eff062f7f3ffffd07,0x37fff062f7f3ffffcc7,0x37fff072f7f3ffffcc6,
      2,0x3ffff062f7f3ffffcc6,2,0x37eff262f7f3ffffcc7,0x3feff262f7f3ffffcc6,2,2,2,0x15d7f063f7f3ffffce9,0x17f7f063f7f3ffffce7,2,2,
      0x15f7f073f7f3ffffce7,2,0x15f7f077f7f3ffffcc7,2,0x15d7f173f7f3ffffce7,0x15d7f177f7f3ffffcc7,2,0x15d7f373f7f3ffffcc7,2,2,0x15c075e2f7f3ffffd49,0x15c07fe2f7f3ffffd09,
      0x17c07fe2f7f3ffffd08,0x37c27fe2f7f3ffffcc8,0x3fe27fe2f7f3ffffcc6,2,2,2,0x1dc07feaf7f3ffffd07,0x1dc87feef7f3ffffcc7,2,2,2,0x15c077e3f7f3ffffd09,
      0x17c077e3f7f3ffffd08,0x37c277e3f7f3ffffcc8,0x3fe277e3f7f3ffffcc6,2,2,2,0x15c177f3f7f3ffffd07,0x15d177f7f7f3ffffcc7,2,2,0x15d377f3f7f3ffffcc7,2,
      2,0x15c07de6f7f3ffffd09,0x1dc07deef7f3ffffd07,0x1dc87deef7f3ffffce7,2,2,2,0x11013022f773ffffdcd,0x11137023f773ffffd4d,0x1333f023f773ffffd4a,0x13bbf023f773ffffd0a,2,
      2,0x333bf023f773ffffd0a,2,0x3b3bf023f773ffffd09,2,0x33b3f223f773ffffcea,2,0x3bb3f223f773ffffce9,2,0x33b3f3a3f773ffffce8,0x33b3f3e3f773ffffcc8,0x33f3f7e3f773ffffcc6,
      2,0x37f3f7e3f773ffffca6,2,2,0x1157f023f773ffffd4a,0x11dff023f773ffffd0a,2,2,2,0x15d7f063f773ffffcea,2,0x1dd7f463f773ffffce8,
      2,2,0x15d7f5e3f773ffffce7,2,0x15d7f7e3f773ffffcc7,0x17d7f7e3f773ffffcc6,0x37d7f7e3f773ffffca6,2,2,0x11377033f773ffffd4a,0x313f7033f773ffffd0a,2,
      0x3b3f7033f773ffffd08,2,0x3bbf7233f773ffffcc8,2,0x3bbf73b3f773ffffcc6,0x3bbf73f3f773ffffca6,2,2,2,0x11377037f773ffffd2a,0x1137743ff773ffffd28,0x113f7c3ff773ffffce8,
      0x193f7cbff773ffffce6,2,2,2,0x15377c7ff773ffffcc8,0x1d377cfff773ffffcc6,2,2,2,0x1d777c7ff773ffffcc6,2,0x1df77c7ff773ffffca6,
      2,0x11137133f773ffffd4b,0x11137137f773ffffd2b,0x1117753ff773ffffd28,0x111f7d3ff773ffffce8,0x191f7dbff773ffffce6,2,2,2,0x15177d7ff773ffffcc8,0x1d177dfff773ffffcc6,2,
      2,0x15577dfff773ffffcc6,2,0x15d77dfff773ffffca6,2,0x1d577d7ff773ffffcc6,2,0x1dd77d7ff773ffffca6,2,0x151f753ff777ffffcc8,2,0x1d5f753ff777ffffcc6,
      2,2,0x151f753ff77fffffcc7,0x151f753fff7fffffca7,0x1d1f753fffffffffca5,0x1d9f753fffffffffc85,2,2,0x11137373f773ffffd0b,0x131373f3f773ffffd09,0x13937bf3f773ffffcc9,0x1b937ffbf773ffffcc6,
      2,2,2,2,0x339373f3f773ffffcc9,2,0x3bb373f3f773ffffcc7,2,0x3bbb73f3f773ffffca7,2,0x115377f3f773ffffd08,0x11d37ff3f773ffffcc8,
      0x19d37ffbf773ffffcc6,2,2,2,2,0x15d377f3f773ffffcc8,2,0x1dd777f3f773ffffcc6,2,2,0x13413122f773ffffdca,0x33c33322f773ffffd4a,
      2,0x3be33322f773ffffd48,2,0x3bfb3322f773ffffd08,2,2,0x33e3b322f773ffffd48,0x33ebf322f773ffffd08,0x33eff322f773ffffd07,2,2,0x33fbb322f773ffffd08,
      2,2,0x33c333a2f773ffffd49,0x33c33be2f773ffffd09,0x33c33fe2f773ffffd08,0x37c33fe6f773ffffcc8,2,0x3fc73fe6f773ffffcc6,2,2,2,0x17c17162f773ffffd4a,
      2,2,0x17c5f162f773ffffd48,0x17cff162f773ffffd08,0x17eff162f773ffffd07,0x37fff162f773ffffcc7,0x37fff172f773ffffcc6,2,0x3ffff162f773ffffcc6,2,2,2,
      0x17c175e2f773ffffd48,0x17c17fe2f773ffffd08,0,2,0x17c17de6f773ffffd08,2,2,0x13537123f773ffffd4a,0x1373f123f773ffffd48,0x13fbf123f773ffffd08,2,2,
      0x337bf123f773ffffd08,2,0x3b7bf123f773ffffd07,2,0x1357f123f773ffffd48,0x13dff123f773ffffd08,2,2,2,2,0x13537133f773ffffd49,0x13537137f773ffffd29,
      2,0x13413363f773ffffd6a,0x134133e3f773ffffd69,0x13c13be3f773ffffd29,2,2,0x134137e3f773ffffd68,0x13c13fe3f773ffffd28,2,2,0x17413fe7f773ffffd08,2,
      2,2,0x13413373f773ffffd69,0x13513377f773ffffd29,2,0x13753377f773ffffd27,0x337f3377f773ffffcc7,2,0x337fb377f773ffffcc6,2,0x3b7f3377f773ffffcc6,2,
      2
    ] = some [] := by decide +kernel

private theorem chunk_20 :
    checkFlat 20 22 true 0x4000c08bd4cbffff 18 14 5 [
      0x10103022f537ffffdee,0x10143022f53fffffdec,0x101c3022fd3fffffdac,0x181c3022fdbfffffdaa,0x189c3022ffffffffd4a,0x18dc3022ffffffffd49,0x1ddc7062ffffffffcc9,0x1fdd7162ffffffffcc6,2,2,2,0x1ddc7462ffffffffcc8,
      2,0x1dddf062ffffffffcc7,0x1ddff062ffffffffca7,0x1ffff062ffffffffca5,2,2,2,0x1ddc75e2ffffffffcc6,2,2,2,0x1a9c3022ffffffffd49,
      0x3b9e3222ffffffffcc9,0x3bdf3322ffffffffcc6,2,2,2,2,0x3bbfb222ffffffffcc6,2,0x3bbff222ffffffffca6,0x3bfff222ffffffffca5,2,0,
      0x3b9e33a2ffffffffcc7,2,2,2,0x3c9c3822fdbfffffd2a,0x3cdc3c22fdbfffffd28,2,0x3cdc3c66fdbfffffce8,0x3cdc3de6fdbfffffce6,0x3cdc3fe6fdbfffffcc6,0x3edc3fe6fdbfffffcc5,2,
      2,0x3cdc3c7efdbfffffce6,0,0x3cdc3c7ffdbfffffcc6,2,0x3ebc3822fdbfffffd28,2,0x3ebe3822fdbfffffd08,0x3ebfb822fdbfffffd06,0x3fbff823fdbfffffca6,0x3ffff823fdbfffffca5,2,
      2,2,0x3ebff822fdbfffffce6,0x3efff822fdbfffffce5,0x3ffff862fdffffffc85,0x3ffff962fdffffffc84,2,2,0,2,0x3c9c3caafdbfffffd27,0x3c9c3ceefdbfffffce7,
      2,0x3c9c3cfefdbfffffce6,0x3c9c3cfffdbfffffcc6,2,0x3c9c3eeafdbfffffce7,2,2,0x3c9c3caefdbfffffd07,0x3c9c3cbefdbfffffd06,0x3c9c3cbffdbfffffce6,2,0x183cb02afd3fffffda8,
      0x383eb02afd3fffffd68,2,0x3a3eb02afd3fffffd67,0x3bbeb22aff3fffffce7,2,2,2,0x3bbeb22affbfffffce6,0x3bbeb22affffffffcc6,0x3bfeb22affffffffcc5,2,0x18bef02afd3fffffd48,
      2,2,2,0x3cbcb82afd3fffffd28,2,0x3ebcb82afd3fffffd27,2,2,2,0x183cb82efd3fffffd68,2,2,
      0x141c7026f53fffffd6c,0x1c3cf02ef53fffffd68,0x3c3ef02ef53fffffd28,2,0x3e3ef02ef53fffffd27,2,0x1cbef02ef53fffffd28,2,2,0x3cbcf82efd3fffffce8,0x3ebcf82efd3fffffce7,2,
      2,2,0x3cbcf82efdbfffffce7,2,0x1c3cf82ef53fffffd48,2,0x145df026f53fffffd69,0x14dff026f53fffffd29,0x16fff026f53fffffd27,0x36fff026f53fffffd07,0x3efff026f53fffffd06,0x3efff826fd3fffffcc6,
      2,0x3efff826fdbfffffcc5,2,2,2,0x155ff027f53fffffd09,0x177ff027f53fffffd07,0x377ff027f53fffffce7,0x3f7ff027f53fffffce6,2,2,0x175ff127f53fffffd07,
      2,0x175ff367f53fffffcc7,0x175ff3e7f53fffffcc6,2,2,0x155ff137f53fffffd07,0,0x155ff377f53fffffcc7,2,2,0x15ddf066f57fffffce9,2,
      0x17ddf166f57fffffce7,2,2,2,0x15ddf066f5ffffffce8,2,0x1c5c7426f53fffffd69,0x3cdc7c26fd3fffffce9,0x3efc7c26fd3fffffce7,2,0x3efe7c26fd3fffffcc7,2,
      2,0x3cdc7caefd3fffffce7,2,0,0x3cdc7c26fdbfffffce8,2,0x1ddc7466f57fffffce9,2,2,0x1ddc75e6f57fffffce7,2,2,
      0x1ddc7466f5ffffffce8,2,0x1c5c7c66f53fffffd29,0x1c5c7ceef53fffffd27,0x1cdc7eeef53fffffce7,2,2,0,0x1c5c7de6f53fffffd27,0x1cdc7fe6f53fffffce7,0x1edc7fe6f53fffffce6,2,
      2,0x1d5c7fe7f53fffffcc7,0x1f5c7fe7f53fffffcc6,2,2,2,0x141c743ef53fffffd69,0x141c7c3ef53fffffd49,0x1c1c7cbef53fffffd47,0x1c9c7efef53fffffce7,2,2,
      2,0x3c9c7cbefd3fffffce7,2,2,0x3c9c7cbefdbfffffce6,0x3c9c7cbeffffffffca6,0x3cdc7cbeffffffffca5,2,0x3e9c7cbeffffffffca5,2,0x141c743ff53fffffd49,0x141d753ff53fffffd47,
      0x151d777ff53fffffce7,2,2,2,0x151f753ff53fffffd07,2,2,0x141c7c7ef53fffffd29,0x1c1c7cfef53fffffd27,0x1c9c7efef53fffffce7,2,2,
      0x3c9c7cfefd3fffffcc7,2,2,0x3c9c7cfefdbfffffcc6,2,2,0x10113022f537ffffded,0x11137023f537ffffd6d,0x1333f023f537ffffd6a,0x13bbf023f537ffffd2a,2,2,
      0x333bf023f537ffffd2a,2,0x3b3bf023f537ffffd29,2,0x33b3f223f737ffffcea,2,0x3bb3f223f737ffffce9,2,0x33b3f3a3f737ffffce8,0x33b3f3e3f737ffffcc8,0x33f3f7e3f737ffffcc6,2,
      2,2,0x33b3f223f7b7ffffce9,2,0x1157f023f537ffffd6a,0x11dff023f537ffffd2a,2,2,0x155ff027f537ffffd0a,2,0x1d5ff427f537ffffd08,2,
      0x1d5ffc67f537ffffcc8,0x1d5ffceff537ffffcc6,2,0,0x1d5ffde7f537ffffcc6,2,0x1d5fffe7f537ffffca6,0x1f5fffe7f537ffffca5,2,0x155ff43ff537ffffd07,0x155ffc3ff537ffffce7,2,
      0,0x155ffc7ff537ffffcc7,2,2,0x15d7f063f577ffffcea,2,0x1dd7f463f577ffffce8,2,2,0x15d7f5e3f577ffffce7,2,0x15d7f7e3f577ffffcc7,
      0x17d7f7e3f577ffffcc6,2,2,0x15d7f063f5f7ffffce9,2,0x13537123f537ffffd6a,0x33d37323f737ffffcea,2,0x3bf37323f737ffffce8,2,0x3bfb7323f737ffffcc8,2,
      0x33d373a3f737ffffce9,2,0x33d37323f7b7ffffce9,2,0x17d37163f577ffffcea,2,0x1fd77563f577ffffce7,2,2,2,0x17d375e3f577ffffce8,2,
      2,0x17d37163f5f7ffffce9,2,0x13537363f537ffffd2a,0x135373e3f537ffffd29,0x13d37be3f537ffffce9,0x1bd37febf537ffffce6,0x1fd37feff537ffffca6,2,0x1fd77feff537ffffca5,0x1fdf7feff537ffffc85,2,
      0x1bdb7feff537ffffca6,2,2,2,0x1bd3fbe3f5b7ffffce6,2,0x1bdbfbe3f5b7ffffcc6,2,2,0x135377e3f537ffffd28,0x13d37fe3f537ffffce8,0x1bd37febf537ffffce6,
      0x1bdb7feff537ffffca6,2,2,2,2,0x17537fe7f537ffffcc8,0x1f537feff537ffffcc6,0x1f5b7feff537ffffca6,2,2,2,0x1f577fe7f537ffffcc6,
      2,0x1f5f7fe7f537ffffca6,2,0x11137133f537ffffd6b,0x11137137f537ffffd4b,0x1117753ff537ffffd48,0x111f7d3ff537ffffd08,0x191f7dbff537ffffd06,0x199f7ffff537ffffca6,0x19df7ffff537ffffca5,2,0x1b9f7ffff537ffffca5,
      2,2,2,2,0x15177d7ff537ffffce8,0x1d177dfff537ffffce6,0x1d977ffff537ffffca6,0x1f977ffff537ffffca5,2,2,2,0x15577dfff537ffffce6,
      0x15d77ffff537ffffca6,0x17d77ffff537ffffca5,2,2,0x15d77dfff577ffffca6,2,0x15d77dfff5f7ffffca5,2,0x1d577d7ff537ffffce6,2,0x1dd77d7ff577ffffca6,2,
      0x1dd77d7ff5f7ffffca5,2,0x151f753ff537ffffd08,2,0x1d5f753ff537ffffd06,2,0x1ddf757ff577ffffca6,2,0x1ddf75fff577ffffca5,2,0x1ddf757ff5f7ffffca5,2,
      0x11137373f537ffffd2b,0x131373f3f537ffffd29,0x13937bf3f537ffffce9,0x1b937ffbf537ffffce6,0x1f937ffff537ffffca6,0x1f977ffff537ffffca5,0x1f9f7ffff537ffffc85,2,2,0x1b9b7ffff537ffffca6,0x1b9f7ffff537ffffca5,0x1f9f7ffff537ffffc85,
      0x1fdf7ffff537ffffc84,0x1fdf7ffff577ffffc64,0x1fdf7ffff5f7ffffc63,2,2,2,2,0x339373f3f737ffffcc9,2,0x3bb373f3f737ffffcc7,2,0x3bbb73f3f737ffffca7,
      2,0x339373f3f7b7ffffcc8,2,0x115377f3f537ffffd28,0x11d37ff3f537ffffce8,0x19d37ffbf537ffffce6,0x19db7ffff537ffffca6,0x19df7ffff537ffffca5,2,2,2,2,
      0x15537ff7f537ffffcc8,0x1d537ffff537ffffcc6,0x1d5b7ffff537ffffca6,2,2,0x15577ffff537ffffcc6,0x155f7ffff537ffffca6,2,0x155f7ffff537ffffca6,2,0x1d577ff7f537ffffcc6,2,
      0x1d5f7ff7f537ffffca6,2,0x15d377f3f577ffffcc8,2,0x1dd777f3f577ffffcc6,2,2,0x15d377f3f5f7ffffcc7,2,0x10353032f537ffffdea,0x303f3032f537ffffd8a,2,
      0x323fb032f537ffffd88,0x32bff032f537ffffd48,0x32fff032f537ffffd47,0x37fff072f577ffffcc7,0x37fff172f577ffffcc6,2,2,2,0x37fff072f5f7ffffcc6,2,2,0x33bfb232f737ffffd08,
      2,2,2,0x33bfb232f7b7ffffd07,0x33bfb232fff7ffffcc7,0x33ffb232fff7ffffcc6,2,2,0x3a3f3032f537ffffd88,0x3ebf3832fd37ffffd08,2,2,
      2,2,0x3bbf3232f737ffffd08,2,2,2,0x3bbf3232f7b7ffffd07,0x3bbf3232fff7ffffcc7,0x3bff3232fff7ffffcc6,2,2,0x143d7036f537ffffd6a,
      2,0x147df036f537ffffd68,0x14fff036f537ffffd28,0x16fff036f537ffffd27,2,2,0x15fdf076f577ffffce8,2,2,2,0x15fdf076f5f7ffffce7,2,
      2,0x143d743ef537ffffd68,0x143d7c3ef537ffffd48,2,0x143d7c7ef537ffffd28,2,2,0x11377033f537ffffd6a,0x1337f033f537ffffd68,0x13bff033f537ffffd28,2,2,
      0x33b7f233f737ffffce8,2,0x3bb7f233f737ffffce7,2,2,0x33b7f233f7b7ffffce7,2,0x1177f033f537ffffd68,0x11fff033f537ffffd28,2,2,0x15f7f073f577ffffce8,
      2,2,2,0x15f7f073f5f7ffffce7,2,2,0x11377133f537ffffd69,0x11377373f537ffffd29,0x133773f3f537ffffd27,0x13b77bf3f537ffffce7,2,2,
      0x33b773f3f737ffffcc7,2,0x3bb773f3f737ffffcc6,2,0x33b773f3f7b7ffffcc6,2,2,0x10353037f537ffffdaa,0x1035343ff537ffffda8,0x103d3c3ff537ffffd68,2,2,
      0x14353c7ff537ffffd48,2,2,2,0x10353137f537ffffda9,0x11353377f537ffffd49,0x133533f7f537ffffd47,0x13b53bf7f537ffffd07,2,2,0x33b733f7f737ffffcc7,2,
      0x3bb733f7f737ffffcc6,2,0x33b7b3f7f737ffffcc6,2,0x33b733f7f7b7ffffcc6,2,2,0x13753377f537ffffd47,0x33f73377f737ffffcc7,2,0x3bf73377f737ffffcc6,2,
      0x33f7b377f737ffffcc6,2,0x33f73377f7b7ffffcc6,2,0x17f57377f577ffffcc7,2,2,0x17f5f377f577ffffcc6,2,0x17f57377f5f7ffffcc6,2
    ] = some [] := by decide +kernel

private theorem chunk_21 :
    checkFlat 20 62 true 0x4000c08bd4cbffff 18 14 6 [
      0x35103022f532ffffdce,0x3f303022f532ffffdcb,0x3fb83822fd32ffffd4b,2,2,0x3fb83caafd32ffffd48,0x3fb83ceefd32ffffd08,2,2,0x3fb83eeafd32ffffd08,2,0x3fb83feafd32ffffd07,
      0x3fb83febfd32ffffce7,2,0x3fb83caefd32ffffd28,2,0x3fb83822fdbaffffd49,0x3fb83822fffaffffd09,0x3ff83822fffaffffd08,0x3ff87862fffaffffcc8,2,2,0,0x3fb83822fdbeffffd29,
      0x3fbc3822fdbeffffd28,0x3fbc7826fdbeffffce8,2,2,0x3fb23222f732ffffd4b,2,0x3fb3b222f732ffffd49,0x3fb3f223f733ffffce9,0x3ff7f223f733ffffce7,2,2,0x3fb3f333f733ffffce7,
      0x3fb3f337f733ffffcc7,2,0x3fb3f373f733ffffcc7,2,0,0x3fbbf222f732ffffd09,0x3ffff222f732ffffd07,0x3ffff226f736ffffcc7,2,0x3ffff226f73effffcc6,0x3ffff226ff3effffca6,0x3ffff226ffbeffffca5,
      2,0x3ffff262f772ffffcc7,2,0x3ffff262f7f2ffffcc6,0x3ffff262fff2ffffca6,0x3ffff262fffaffffca5,2,2,0x3fb233a2f732ffffd49,0x3fb233e3f732ffffd09,0x3ff237e3f732ffffd07,0x3ff23fe7f732ffffcc7,
      0x3ff23feff732ffffcc6,0x3ffa3feff732ffffca6,2,2,0x3ff277e3f772ffffcc7,2,0x3ff277e3f7f2ffffcc6,0x3ff277e3fff2ffffca6,0x3ff277e3fffaffffca5,2,0x3fb333f3f732ffffd07,0x3fb333f7f732ffffce7,
      2,0x3fb373f3f733ffffcc7,2,0,0x3fb23be2f732ffffd09,0x3ff23fe2f732ffffd07,0x3ff23fe6f732ffffce7,2,0x3ff27fe2f772ffffcc7,2,0x3ff27fe2f7f2ffffcc6,0x3ff27fe2fff2ffffca6,
      0x3ff27fe2fffaffffca5,2,0x3fb23feaf732ffffd07,0x3fb23feef732ffffce7,2,0x3fba3feef732ffffcc7,2,2,0x3fb23222f7b2ffffd4a,0x3fb23222fff2ffffd0a,0x3ff23222fff2ffffd09,0x3ff27262fff2ffffcc9,
      0x3ff7f262fff2ffffcc6,0x3ffff262fff2ffffca6,2,2,2,0x3ff277e2fff2ffffcc6,0x3ff27fe2fff2ffffca6,0x3ff27feafff2ffffca5,2,0x3ff277e3fff2ffffca6,2,2,
      0x3fb23222fffaffffd09,0x3fba3222fffeffffcc9,0x3fbe3222fffeffffcc8,2,0x3fbeb22afffeffffcc6,2,0x3fbef22afffeffffca6,2,2,0x3f3a3022f532ffffd8b,2,0x3f3bb022f532ffffd89,
      0x3f3bf023f533ffffd29,0x3f7ff023f533ffffd27,0x3f7ff027f537ffffce7,2,0x3f7ff027f53fffffce6,0x3f7ff027fd3fffffcc6,0x3f7ff027fdbfffffcc5,2,0x3ffff063f573ffffcc7,2,2,0x3ffff063f5f3ffffcc6,
      2,0x3f3bf133f533ffffd27,0x3f3bf137f533ffffd07,2,0x3f3bf373f533ffffce7,0x3f3bf3f3f533ffffce6,0x3fbbfbf3f533ffffca6,2,2,2,0,0x3fbbf022f532ffffd49,
      0x3ffff022f532ffffd47,0x3ffff026f536ffffd07,2,0x3ffff026f53effffd06,0x3ffff026fd3effffce6,0x3ffff026fdbeffffce5,2,0x3ffff062f572ffffd07,2,0x3ffff062f5f2ffffd06,0x3ffff062fff2ffffcc6,0,
      0x3ffff062fffaffffcc5,2,2,0x3d543422f532ffffdca,0x3ddc3c22fd32ffffd4a,2,2,0x3ddc3caafd32ffffd48,0x3ddc3eeafd32ffffd08,0x3ddc3feafd32ffffd07,0x3ddc3febfd32ffffce7,2,
      2,0x3ddc3caefd32ffffd28,0x3ddc3cbefd32ffffd27,0x3ddc3cbffd32ffffd07,2,0x3ddc3c22fdbaffffd48,0x3ddc3c22fffaffffd08,0,0x3fdc3c22fffaffffd07,0x3fde3e22fffaffffcc7,2,2,
      2,0x3dd47462f572ffffd4a,2,0x3dd5f462f572ffffd48,0x3ddff462f572ffffd08,2,2,0x3dd7f463f573ffffce8,2,2,0,0x3dd475e2f572ffffd48,
      0x3dd47fe2f572ffffd08,0x3fd47fe2f572ffffd07,0x3fd67fe2f772ffffcc7,2,0x3fd67fe2f7f2ffffcc6,0x3fd67fe2fff2ffffca6,0x3fd67fe2fffaffffca5,2,0x3dd47feaf572ffffd07,0x3ddc7feef572ffffcc7,0x3ddc7ffef572ffffcc6,0x3ddc7ffff572ffffca6,
      0x3ddd7ffff572ffffca5,2,2,0x3dd477e3f572ffffd08,0x3fd477e3f572ffffd07,0x3fd677e3f772ffffcc7,2,0x3fd677e3f7f2ffffcc6,0x3fd677e3fff2ffffca6,0x3fd677e3fffaffffca5,2,2,
      0x3dd47462f5f2ffffd49,0x3dd47462fff2ffffd09,0x3fd47462fff2ffffd08,0x3fd67662fff2ffffcc8,2,0x3fd677e2fff2ffffcc6,0x3fd677e3fff2ffffca6,2,0x3fd67fe2fff2ffffca6,0x3fd67feafff2ffffca5,2,0x3dd47462fffaffffd08,
      0x3ddc7462fffeffffcc8,0,2,0x3d5c7426f536ffffd4a,2,0x3d5df426f536ffffd48,0x3ddff426f536ffffd08,2,2,0x3d5ff427f537ffffce8,2,2,
      0,0x3d5c743ef536ffffd48,0x3d5c7c3ef536ffffd28,0x3d5c7cbef536ffffd27,0x3ddc7efef536ffffcc7,0x3ddc7ffef536ffffcc6,0x3ddc7ffff536ffffca6,0x3ddd7ffff536ffffca5,2,2,2,0x3d5c743ff536ffffd28,
      2,0x3d5c7426f53effffd49,0x3d5c7426fd3effffd29,0x3d5c7426fdbeffffd28,0x3ddc7426fffeffffcc8,0,0x3fdc7426fffeffffcc7,2,2,0x3d543c66f532ffffd6a,0x3d543ceef532ffffd68,0x3dd43eeef532ffffd28,
      2,2,0x3d5c3ceef532ffffd48,2,0x3d543de6f532ffffd68,0x3dd43fe6f532ffffd28,0x3fd43fe6f532ffffd27,0x3fd63fe6f732ffffce7,2,0x3fd63fe6f7b2ffffce6,0x3fd63fe6fff2ffffca6,0,
      0x3fd63fe6fffaffffca5,2,2,0x3d543fe7f532ffffd28,0x3f543fe7f532ffffd27,0x3fd63fe7f732ffffcc7,2,2,0x3fd63fe7f7b2ffffcc6,2,2,0x3d543c7ef532ffffd68,
      0x3d5c3c7ef532ffffd48,2,0x3d543c7ff532ffffd48,2,0x37513122f532ffffdca,0x37d33322f732ffffd4a,2,0x37f3b322f732ffffd48,0x37fbf322f732ffffd08,0x37fff322f732ffffd07,0x37fff326f736ffffcc7,2,
      0x37fff326f73effffcc6,0x37fff326ff3effffca6,2,2,0x37fbb322f732ffffd28,2,0x37d333a2f732ffffd49,0x37d33be2f732ffffd09,0x37d33fe2f732ffffd08,0x37d33fe6f732ffffce8,2,2,
      0x37d33322f7b2ffffd49,0x37d33322fff2ffffd09,0,0x3fd33322fffaffffd07,0x3fdb3322fffeffffcc7,0x3fdf3322fffeffffcc6,2,2,0x3fdb3b22fffaffffcc7,2,2,0x37d17162f572ffffd4a,
      2,0x37d5f162f572ffffd48,0x37dff162f572ffffd08,2,2,0x37ddf166f576ffffce8,2,2,0x37ddf166f57effffce7,0x37ddf166fd7effffcc7,2,0x37d175e2f572ffffd48,
      0x37d17fe2f572ffffd08,0,2,0x37d17de6f572ffffd08,2,2,0x37d17162f5f2ffffd49,0x37d17162fff2ffffd09,0,0x3fd17162fffaffffd07,0x3fd97162fffeffffcc7,0x3fdd7162fffeffffcc6,
      0x3fdd7166fffeffffca6,2,2,0x3fd97962fffaffffcc7,2,2,0x37537123f533ffffd4a,0x3773f123f533ffffd48,0x37fbf123f533ffffd08,2,2,0x377bf123f533ffffd28,
      2,0x3757f123f533ffffd48,0x37dff123f533ffffd08,2,2,0x375ff127f537ffffce8,2,2,0x375ff127f53fffffce7,0x375ff127fd3fffffcc7,2,0x37537133f533ffffd49,
      0x37537137f533ffffd29,2,0,0x37513363f532ffffd6a,0x375133e3f532ffffd69,0x37d13be3f532ffffd29,2,2,0x375137e3f532ffffd68,0x37d13fe3f532ffffd28,2,2,
      0x37513fe7f532ffffd28,2,2,0x37513373f532ffffd69,0x37513377f532ffffd49,2,0x35353032f532ffffdca,0x353f3032f532ffffd8a,2,0x373fb032f532ffffd88,0x37bff032f532ffffd48,0x37fff032f532ffffd47,
      0x37fff072f572ffffd07,2,0x37fff072f5f2ffffd06,0x37fff072fff2ffffcc6,0,2,2,0x37bfb232f732ffffd28,2,2,0x37bfb232f7b2ffffd27,0x37bfb232fff2ffffce7,
      0x37ffb232fff2ffffce6,0x37fff272fff2ffffca6,0,2,2,0x353d7036f536ffffd4a,2,0x357df036f536ffffd48,0x35fff036f536ffffd08,0x37fff036f536ffffd07,0x37fff236f736ffffcc7,2,
      0x37fff236f7b6ffffcc6,2,2,0x35fdf076f576ffffce8,2,2,0x35fdf076f5f6ffffce7,2,0x353d743ef536ffffd48,0x353d7c3ef536ffffd28,2,0x353d7c7ef536ffffd08,
      2,2,0x353d7036f53effffd49,0x353d7036fd3effffd29,0x3d3d7036fdbeffffd27,0x3dbd7036fffeffffcc7,0x3dfd7036fffeffffcc6,0x3dfd7076fffeffffca6,2,0x3fbd7036fffeffffcc6,2,2,
      0x3dbd7836fdbeffffce7,2,2,0x35377033f533ffffd4a,0x3737f033f533ffffd48,0x37bff033f533ffffd08,2,2,0x37b7f233f733ffffce8,2,2,0x37b7f233f7b3ffffce7,
      2,0x3577f033f533ffffd48,0x35fff033f533ffffd08,2,2,0x35f7f073f573ffffce8,2,2,0x35f7f073f5f3ffffce7,2,0x35377133f533ffffd49,0x35377373f533ffffd09,
      0x373773f3f533ffffd07,0x37b77bf3f533ffffcc7,2,2,0x37b773f3f733ffffcc7,2,0x37b773f3f7b3ffffcc6,2,2,0,0x35353037f532ffffd8a,0x3535343ff532ffffd88,
      0x353d3c3ff532ffffd48,2,2,0x35353c7ff532ffffd48,2,2,0x35353137f532ffffd89,0x35353377f532ffffd49,0x373533f7f532ffffd47,0x37b53bf7f532ffffd07,2,2,
      0x37b733f7f732ffffce7,2,0x37b7b3f7f732ffffce6,0x37bff3f7f732ffffca6,0x37fff3f7f732ffffca5,0x37fff3f7f772ffffc85,0x37fff3f7f7f2ffffc84,0x37fff3f7fff2ffffc64,2,2,0x37b733f7f7b2ffffce6,0x37b733f7fff2ffffca6,
      0x37f733f7fff2ffffca5,0x37f773f7fff2ffffc85,0x37f7f3f7fff2ffffc84,0x37fff3f7fff2ffffc64,2,2,2
    ] = some [] := by decide +kernel

private theorem chunk_22 :
    checkFlat 19 30 false 0x1000b08bf19bfbff 15 16 5 [
      0x14002c22fd76feffded,0x15002c22ff77ffffd6d,0x17002c22fff7ffffd6b,0x17802c22fff7ffffd4b,0x1fc0aca2fff7ffffd47,0x1fc0ece2fff7ffffd07,2,0x1fc0ede2fff7ffffd06,0x1fc0ffe3fff7ffffca6,0,0x1fc0fff3fff7ffffca5,2,
      2,0x3fc8aca2fff7ffffd07,0x3fe8aca2fff7ffffd06,0x3ffaaca2fff7ffffcc6,2,0x3ffbaca2fff7ffffcc5,0x3ffbeca3fff7ffffc85,0x3fffeca3fff7ffffc84,0x3fffeca7fff7ffffc64,2,2,2,
      0x1fcaeca2fff7ffffce7,2,2,2,0x1fc0aee2fff7ffffd07,0x1fc0afe2fff7ffffd06,0x1fc0bfe3fff7ffffcc6,0x1fc0bff3fff7ffffcc5,0x1fd0bff7fff7ffffc85,2,2,2,
      0x1fc0afe2fff7ffffd06,0x1fc0bfe3fff7ffffcc6,0x1fc0bff3fff7ffffcc5,0x1fd0bff7fff7ffffc85,2,2,2,0x37822e22fff7ffffceb,0x3fc2aea2fff7ffffce7,2,0x3fcaaea2fff7ffffcc7,2,
      2,0x3fc2aee2fff7ffffcc7,0x3fc2afe2fff7ffffcc6,2,0x3fa22e22fff7ffffce9,0x3faa2e22fff7ffffcc9,2,2,0x37a3ae22fff7ffffce8,2,2,2,
      0x37822fa2fff7ffffce9,2,0x37822fe2fff7ffffcc9,0x37c22fe2fff7ffffcc8,0x37c26fe2fff7ffffca8,0x37c7efe2fff7ffffca5,0x37cfefe2fff7ffffc85,2,2,2,0x15012c22ff77ffffd6c,0x15136c23ff77ffffcec,
      0x1733ec23ff77ffffce9,2,2,2,0x1557ec23ff77ffffce9,2,2,2,0x15376c33ff77ffffce9,2,2,2,
      0x15136d33ff77ffffcea,2,2,0x15002d22ff77ffffd6c,0x15003f63ff77ffffcec,0x17003fe3ff77ffffcea,0x17803fe3ff77ffffcca,0x1fc0bfe3fff7ffffcc6,0x1fc0ffe3fff7ffffca6,2,2,2,
      0,2,0x15403fe3ff77ffffcea,0x15c03fe3ff77ffffcca,0x1fc0bfe3fff7ffffcc6,2,2,2,0,2,0x15003f73ff77ffffceb,2,
      0x15013f73ff77ffffcea,2,2,0x17412d22ff77ffffd69,0x37c32f22ff77ffffce9,2,0x3fe32f22ff77ffffce7,0x3feb2f22ff77ffffcc7,2,2,0x37e3af22ff77ffffce7,2,
      2,0x37c32fa2ff77ffffce8,2,0x17c16d62ff77ffffd09,2,0x17c5ed62ff77ffffd07,0x17cfed62ff77ffffcc7,0x17efed62ff77ffffcc6,2,2,2,0x17c16de2ff77ffffd08,
      2,0x17536d23ff77ffffce9,0x1773ed23ff77ffffce7,2,2,0x1757ed23ff77ffffce7,2,2,2,0x17536d33ff77ffffce8,2,0x17413f63ff77ffffce9,
      0x17413fe3ff77ffffce8,0x17c13fe3ff77ffffcc8,2,0x17413fe3ff77ffffce8,0x17c13fe3ff77ffffcc8,2,0x17413f73ff77ffffce8,2,0x17413f73ff77ffffce8,2,0x14102c22fd77feffdad,0x14112c22fd77feffdac,
      0x15136c23fd77feffd2c,0x1733ec23fd77feffd29,0x17bbec23fd77feffce9,2,2,0x373bec23fd77feffce9,2,0x3f3bec23fd77feffce8,0x3fbbec23fd77feffcc8,0x3ffbeca3fdf7feffcc5,0x3ffbece3fdf7feffca5,0x3ffbede3fdf7feffca4,
      2,0x3ffbeee3fdf7feffc85,0x3ffbefe3fdf7feffc84,2,0x3ffbefe3fdf7feffc84,2,2,2,0x1557ec23fd77feffd29,0x15dfec23fd77feffce9,2,2,
      0x155fec27fd77feffce9,2,0x155fec3ffd77feffce7,0,0x155ffc3ffd77feffcc7,0x155ffd3ffd77feffcc6,2,0x15d7ec63fd77feffce9,2,0x15d7ede3fd77feffce7,0x15d7efe3fd77feffcc7,0x17d7efe3fd77feffcc6,
      0x37d7efe3ff77feffc86,0x3ff7efe3ff77feffc84,0x3fffefe3ff77feffc64,2,0x3fffefe3ff77feffc64,2,2,2,0x17536d23fd77feffd29,2,0x17d36d63fd77feffce9,2,
      0x17d36de3fd77feffce8,2,2,0x15136d33fd77feffd2a,0x15137d37fd77feffcea,0x15177d3ffd77feffce8,0x151f7d3ffd77feffcc8,2,0x151f7d3ffd77feffcc8,2,0,2,
      0x14352c32fd77feffda9,0x343f2c32fd77feffd49,2,0x363fac32fd77feffd47,0x36bfec32fd77feffd07,0x36ffec32fd77feffd06,0x37ffec72fd77feffcc6,0x37ffed72fd77feffcc5,2,2,2,0x37bfae32ff77feffcc7,
      2,2,2,2,0x3e3f2c32fd77feffd47,0x3ebf2c32fd77feffd27,2,0x3fbf2e32ff77feffcc7,2,2,2,2,
      0x143d6c36fd77feffd49,2,0x147dec36fd77feffd47,0x14ffec36fd77feffd07,0x16ffec36fd77feffd06,2,2,0x15fdec76fd77feffce7,2,2,2,2,
      0x15376c33fd77feffd29,0x1737ec33fd77feffd27,0x17bfec33fd77feffce7,2,2,2,0x1577ec33fd77feffd27,0x15ffec33fd77feffce7,2,2,0x15f7ec73fd77feffce7,2,
      2,2,0x15376d33fd77feffd28,2,0x14353c37fd77feffd49,0x14353c3ffd77feffd48,0x143d3c3ffd77feffd28,2,0x14353d37fd77feffd48,0x15353f77fd77ffffcc8,0x17353ff7fd77ffffcc6,0x17b53ff7fd77ffffca6,
      2,2,0x15753ff7fd77ffffcc6,0x15f53ff7fd77ffffca6,2,2,0x17753f77fd77ffffcc6,2,2,0,0x14353d37fd77feffd48,0x15353f77fd77ffffcc8,
      0x17353ff7fd77ffffcc6,0x17b53ff7fd77ffffca6,2,2,0x15753ff7fd77ffffcc6,0x15f53ff7fd77ffffca6,2,2,0x17753f77fd77ffffcc6,2,2,0,
      0x35103c22fd76feffd6d,0x3f303c22fd76feffd6a,0x3fb83c22fd76feffd2a,2,2,0x3fb23e22ff76feffcea,2,0x3fb3be22ff76feffce8,2,2,0x3fb23fa2ff76feffce8,2,
      0x3fb23fe2ff76feffcc8,0x3ff23fe2ff76feffcc7,0x3ff27fe2ff76feffca7,2,2,0x3f3a3c22fd76feffd2a,2,0x3f3bbc22fd76feffd28,0x3f3bfc23fd77feffcc8,0x3f7ffc23fd77feffcc6,0x3f7ffc27fd77feffca6,2,
      2,0x3f3bfd33fd77feffcc6,0x3f3bfd37fd77feffca6,2,2,0,0x3fbbfc22fd76feffce8,0x3ffffc22fd76feffce6,0x3ffffc26fd76feffcc6,2,0x3ffffc62fd76feffcc6,2,
      2,0x37513d22fd76feffd69,0x37d33f22ff76feffce9,2,0x37f3bf22ff76feffce7,2,0x37fbbf22ff76feffcc7,2,0x37d33fa2ff76feffce8,2,2,0x37d17d62fd76feffd09,
      2,0x37d5fd62fd76feffd07,0x37dffd62fd76feffcc7,2,2,0x37ddfd66fd76feffcc7,2,2,0x37d17de2fd76feffd08,2,0x37537d23fd77feffce9,0x3773fd23fd77feffce7,
      2,0x377bfd23fd77feffcc7,2,0x3757fd23fd77feffce7,2,2,0x37537d33fd77feffce8,0x37537d37fd77feffcc8,0x37577d3ffd77feffcc6,0x375f7d3ffd77feffca6,2,0x375f7d3ffd77feffca6,
      2,0,0x37513f63fd76ffffce9,0x37513fe3fd76ffffce8,0x37d13fe3fd76ffffcc8,2,0x37513fe3fd76ffffce8,0x37d13fe3fd76ffffcc8,2,0x37513f73fd76ffffce8,0x37513f77fd76ffffcc8,0x37553f7ffd76ffffcc6,
      0x375d3f7ffd76ffffca6,2,2,0,0x35353c32fd76feffd69,0x353f3c32fd76feffd29,2,0x373fbc32fd76feffd27,0x37bffc32fd76feffce7,0x37fffc32fd76feffce6,0x37fffc72fd76feffcc6,2,
      2,0x37bfbe32ff76feffcc7,2,2,2,0x353d7c36fd76feffd09,2,0x357dfc36fd76feffd07,0x35fffc36fd76feffcc7,0x37fffc36fd76feffcc6,2,2,
      0x35fdfc76fd76feffcc7,2,2,2,0x35377c33fd77feffce9,0x3737fc33fd77feffce7,2,2,0x3577fc33fd77feffce7,2,2,0x35377d33fd77feffce8,
      2,0,0x35353c37fd76feffd29,0x35353c3ffd76feffd28,0x353d3c3ffd76feffd08,2,0x35353d37fd76feffd28,0x35353f77fd76ffffcc8,0x37353ff7fd76ffffcc6,0x37b53ff7fd76ffffca6,2,2,
      0x35753ff7fd76ffffcc6,0x35f53ff7fd76ffffca6,2,2,0,0x35103d32fd76feffd6b,0x35103f73fd76ffffceb,0x37103ff3fd76ffffce9,0x37903ff3fd76ffffcc9,2,2,0x35503ff3fd76ffffce9,
      0x35d03ff3fd76ffffcc9,2,2,0x35113f73fd76ffffcea,2,0,0x35103d37fd76feffd2b,0x35143d3ffd76feffd29,0x351c3d3ffd76feffd09,2,0x351c7d3ffd76feffce9,2,
      0x355dfd3ffd76feffce6,0x35dffd3ffd76feffca6,2,2,0x355ffd3ffd77feffca6,2,0,0x35ddfd7ffd76feffca6,2,0x35ddfdfffd76feffca5,0x35ddfffffd76feffc85,0x37ddfffffd76feffc84,
      2,0x35113d37fd76feffd2a,0x35137d37fd77feffcca,0x3733fd37fd77feffcc7,2,0x373bfd37fd77feffca7,2,2,0x3557fd37fd77feffcc7,2,0x355ffd37fd77feffca7,2,
      2,0
    ] = some [] := by decide +kernel

private theorem chunk_23 :
    checkFlat 19 24 false 0x1000b08bf19bfbff 15 16 5 [
      0x4402c22fde6feffded,0x4c02c22ffe6feffdad,0x6c02c22ffe6feffdac,0x27c22e22ffe6feffd2c,0x37c32f22ffe6feffd29,0x37d33f22ffe6feffce9,2,0x37d33f32ffe6feffce8,0x37d33f37ffe6feffca8,0x37d73f3fffe6feffca6,0x37df3f3fffe6feffc86,2,
      2,0,2,2,0x3fe22e22ffe6feffd29,0x3ff23e22ffe6feffce9,2,0x3ff23f32ffe6feffce7,2,0x3ff23f37ffe6feffca7,0x3ff63f3fffe6feffca5,0x3ffe3f3fffe6feffc85,
      2,2,0x3ff33f37ffe6feffca6,2,0x3fea2e22ffe6feffd09,2,0x3ffa2e22ffe6feffce9,2,2,0x27e3ae22ffe6feffd29,2,0x27ebee22ffe6feffce9,
      0x27efee22ffe6feffce8,0x27ffee26ffe6feffca8,0x37ffee36fff6feffca5,0x37fffe36fff6feffc85,0x37ffff36fff6feffc84,2,2,2,0x27ffee3effe6feffca6,0,2,2,
      0x27fbae22ffe6feffce9,2,2,0x27c22fa2ffe6feffd2a,2,2,0xec0aca2ffe6feffda9,0x2fc2aea2ffe6feffd29,2,0x3fe2aea2ffe6feffd27,0x3ff2bea2ffe6feffce7,2,
      2,0x3ffaaea2ffe6feffce7,2,2,0x2fe3aea2ffe6feffd27,2,0x2ffbaea2ffe6feffce7,2,2,0x2fc2afa2ffe6feffd28,2,0x2ec8aca2ffe6feffd69,
      0x3ee8aca2ffe6feffd67,0x3ff8bca2ffe6feffd07,2,2,2,0x3efaaca2ffe6feffd27,2,0x3efbaca2ffe6feffd26,0x3ffbeca3ffe7feffca6,0x3fffeca3ffe7feffca5,0x3fffeca7ffe7feffc85,2,
      0x3ffbeda3ffe7feffca5,2,2,2,2,0xecaeca2ffe6feffd49,0xecfeca2ffe6feffd47,0xfdfeca3ffe7feffcc7,2,2,2,2,
      0xedfeca6ffe6feffd07,2,2,0xeebeca2ffe6feffd47,0xffbeca3ffe7feffcc7,2,2,2,2,0x2efbeca2ffe6feffd07,2,0x3efbeca2ffe6feffd06,
      0x3ffbfca2ffe6feffcc6,0x3ffbfda2ffe6feffcc5,2,2,2,0xec0aee2ffe6feffd69,0xec0afe2ffe6feffd68,0xfc0bfe3ffe6ffffce8,0x1fc0bff3ffe6ffffce6,0x1fd0bff7ffe6ffffca6,2,2,
      0x3fd0bff3ffe6ffffca6,0x3ff0bff3ffe6ffffca5,2,2,0xfc1bff3ffe6ffffce6,0xfd1bff7ffe6ffffca6,2,2,2,0x1fc1bfe3ffe6ffffce6,0x3fd1bfe3ffe6ffffca6,0x3ff1bfe3ffe6ffffca5,
      2,2,2,0,0xec0afe2ffe6feffd68,0xfc0bfe3ffe6ffffce8,0x1fc0bff3ffe6ffffce6,0x1fd0bff7ffe6ffffca6,2,2,0x3fd0bff3ffe6ffffca6,0x3ff0bff3ffe6ffffca5,
      2,2,0xfc1bff3ffe6ffffce6,0xfd1bff7ffe6ffffca6,2,2,2,0x1fc1bfe3ffe6ffffce6,0x3fd1bfe3ffe6ffffca6,0x3ff1bfe3ffe6ffffca5,2,2,
      2,0,0x5402c22ffe7ffffd6d,0x7402c22ffe7ffffd6c,0x27c22e22ffe7ffffcec,0x2fc2aea2ffe7ffffce9,0x2fcaaea2ffe7ffffcc9,2,2,0x2fc2aee2ffe7ffffcc9,0x2fc2afe2ffe7ffffcc8,2,
      0x3fe22e22ffe7ffffce9,2,0x3fea2e22ffe7ffffcc9,2,2,0x27e3ae22ffe7ffffce9,2,2,2,0x27c22fa2ffe7ffffcea,2,2,
      0x5412c22fff7ffffd6b,0x5512c22fff7ffffd4b,0x15752c32fff7ffffd47,0x357f2c32fff7ffffce7,2,2,2,0x157d6c36fff7ffffce7,2,0x157dec36fff7ffffce6,0x15ffec36fff7ffffca6,0x17ffec36fff7ffffca5,
      2,2,2,0x35753c32fff7ffffd07,2,0x35753d32fff7ffffd06,0x35753f73fff7ffffca6,2,0x35753ff3fff7ffffca5,0x35f53ff3fff7ffffc85,2,0,
      0x15753c37fff7ffffce7,0x15753c3ffff7ffffce6,0x157d3c3ffff7ffffcc6,2,0x15753d37fff7ffffce6,0x15753f77fff7ffffca6,2,0x15753ff7fff7ffffca5,0x15f53ff7fff7ffffc85,2,0x15753d37fff7ffffce6,0x15753f77fff7ffffca6,
      2,0x15753ff7fff7ffffca5,0x15f53ff7fff7ffffc85,2,0x5536c23fff7ffffceb,0x773ec23fff7ffffce8,2,2,2,0x557ec23fff7ffffce9,2,2,
      0x15776c33fff7ffffce7,2,2,2,2,0x5536d33fff7ffffce9,2,2,0x5402d22ffe7ffffd6c,0x5403f63ffe7ffffcec,0x7403fe3ffe7ffffcea,0x7c03fe3ffe7ffffcca,
      0xfc0bfe3ffe7ffffcc8,2,2,2,0x5403fe3ffe7ffffceb,0x5c03fe3ffe7ffffccb,0xfc0bfe3ffe7ffffcc8,2,2,2,0x15403f73ffe7ffffcea,2,
      2,0x5413f73ffe7ffffcea,2,2,0x17412d22ffe7ffffd69,0x37c32f22ffe7ffffce9,2,0x3fe32f22ffe7ffffce7,0x3feb2f22ffe7ffffcc7,2,2,0x37e3af22ffe7ffffce7,
      2,2,0x37c32fa2ffe7ffffce8,2,0x37513d22ffe7ffffd09,0x3f713d22ffe7ffffd07,0x3ff93d22ffe7ffffcc7,2,2,0x3f7b3d22ffe7ffffcc7,2,0x3f7bbd22ffe7ffffcc6,
      2,2,0x37513d32ffe7ffffd08,0x37513d37ffe7ffffcc8,0x37553d3fffe7ffffcc6,0x375d3d3fffe7ffffca6,2,2,0,0x17536d23ffe7ffffce9,0x1773ed23ffe7ffffce7,2,
      2,0x1757ed23ffe7ffffce7,2,2,2,0x17536d33ffe7ffffce8,2,0x17413f63ffe7ffffce9,0x17413fe3ffe7ffffce8,0x17c13fe3ffe7ffffcc8,0x1fc1bfe3ffe7ffffcc6,2,
      2,0x17413fe3ffe7ffffce8,0x17c13fe3ffe7ffffcc8,0x1fc1bfe3ffe7ffffcc6,2,2,0x17413f73ffe7ffffce8,2,0x17413f73ffe7ffffce8,2,0x5c06c62fde6feffd6d,0xfc0ece2fde6feffd69,
      0x2fc2eee2ffe6feffce9,0x3fe2eee2ffe6feffce7,2,2,0x2fe3eee2ffe6feffce7,2,2,0x2fc2efe2ffe6feffce8,2,0,0x2fc8ece2fde6feffd29,0x3fe8ece2fde6feffd27,
      0x3ff8fce2fde6feffce7,2,2,0x3ffaece2fde6feffce7,2,0x3ffbece2fde6feffce6,0x3ffbece3fde7feffca6,2,2,2,0xfcaece2fde6feffd29,0xfebece2fde6feffd27,
      0xffbece3fde7feffcc7,2,2,2,0x2ffbece2fde6feffce7,2,0x3ffbece2fde6feffce6,0x3ffbfce2fde6feffcc6,2,2,0xfc0eee2fde6feffd49,0xfc0efe2fde6feffd48,
      0xfc0ffe3fde6ffffce8,0x1fc0fff3fde6ffffce6,0x1fd0fff7fde6ffffca6,2,2,0x3fd0fff3fde6ffffca6,0x3ff0fff3fde6ffffca5,2,2,0xfc1fff3fde6ffffce6,0xfd1fff7fde6ffffca6,2,
      2,2,0,0x17c16d62fde6feffd69,0x37c36f62ffe6feffce9,0x3fe36f62ffe6feffce7,0x3feb6f62ffe6feffcc7,2,2,0x37e3ef62ffe6feffce7,0x37ebef62ffe6feffcc7,2,
      2,2,0,0x37d17d62fde6feffd09,0x3ff17d62fde6feffd07,0x3ff97d62fde6feffce7,2,0x3ffb7d62fde6feffcc7,2,2,2,0x37d17d72fde6feffd08,
      0x37d17d77fde6feffcc8,0x37d57d7ffde6feffcc6,0x37dd7d7ffde6feffca6,2,0x37dd7d7ffde6feffca6,2,0,0x17d36d63fde7feffce9,0x17f3ed63fde7feffce7,0x17fbed63fde7feffcc7,2,2,
      2,0x17d36d73fde7feffce8,2,2,0x17c17f63fde6ffffce9,2,0x17c17f73fde6ffffce8,2,0x17c17f73fde6ffffce8,2,0,0x5c5ec62fde6feffd6a,
      0x5cfec62fde6feffd2a,0x7efec62fde6feffd28,0x27ffec62fde6feffce8,2,0x3fffec62fde6feffce6,0x3ffffc62fde6feffcc6,2,0,0x27efee62ffe6feffcc8,0x3fefee62ffe6feffcc6,2,0,
      0x27efefe2ffe6feffcc6,2,0,0,2,0x5d7ec63fde7feffcea,0x7f7ec63fde7feffce8,2,2,2,0x5d7ed73fde7feffce8,2,
      2,2,0x5ddec66fde6feffd0a,2,2,0x5ddec7efde6feffd08,0,0x5ddfc7ffde6feffcc8,0x5ddfd7ffde6feffcc7,2,0x15ddfd7ffde6feffcc6,2,
      0x35ddfd7ffde6feffca6,2,0x5c06de2fde6feffd6b,0x5c06fe2fde6feffd4b,0x7c06fe2fde6feffd4a,0x27c26fe2ffe6feffcea,0x3fe26fe2ffe6feffce7,0x3ff27fe2ffe6feffca7,2,0x3ff27ff2ffe6feffca6,2,0x3fea6fe2ffe6feffcc7,
      2,0x3ffa6fe2ffe6feffca7,2,2,0x27e3efe2ffe6feffce7,2,0x27ebefe2ffe6feffcc7,2,0x27fbefe2ffe6feffca7,2,2,0,
      0x5c07fe3fde6ffffceb,0x7c07fe3fde6ffffcea,2,0x15c07ff3fde6ffffce9,2,2,0x5c17ff3fde6ffffce9,2,2,0
    ] = some [] := by decide +kernel

private theorem chunk_24 :
    checkFlat 19 20 false 0x1000b08bf19bfbff 15 16 5 [
      0x4042c22fc7efeffded,0x40c2c22fc7efeffdcd,0xc2cac2afc7efeffdc9,0x2c3eac2afc7efeffd69,2,0x2e3fac2afc7efeffd67,0x2f3fec2bfc7ffeffce7,0x2f7fec2bfc7ffeffce6,0x2fffec6bfc7ffeffca6,2,2,2,
      2,0x2f3fec2bfd7ffeffce6,0x2f3fec2bff7fffffca6,0x2f3fec2bffffffffca5,0x2fbfec2bffffffffc85,2,0x2f3fed2bff7fffffca5,2,0x2fbfae2afe7efeffce7,2,2,2,
      2,0x3e3eac2afc7efeffd67,0x3f3ebc2afc7efeffd27,2,2,0x3fbeae2afe7efeffce7,2,2,2,2,0xcaeec2afc7efeffd69,0xcefec2afc7efeffd67,
      0xdffec2bfc7ffeffce7,2,2,2,0xdffec2bfd7ffeffce6,0xdffec2bff7fffffca6,2,0xdffed2bff7fffffca5,2,0xdefec6afc7efeffd27,2,2,
      0xeafec2afc7efeffd67,0xfbfec2bfc7ffeffce7,2,2,2,0xfbfec2bfd7ffeffce6,0xfbfec2bff7fffffca6,2,0xfbfed2bff7fffffca5,2,0x2fafee2afe7efeffce7,2,
      0x3fafee2afe7efeffce6,0x3fbffe2afe7efeffca6,0x3fbffe3afe7efeffca5,2,2,2,2,2,0x2cacac2afc7efeffd89,0x3eacac2afc7efeffd87,0x3fbcbc2afc7efeffd27,2,
      2,2,0x3faeae2afe7efeffd07,2,0x3fafae2afe7efeffd06,2,2,2,2,0xc2cac2efc7efeffda9,0xc2cac3efc7efeffda8,0xc3cbc3ffc7efeffd48,
      0xc3dbd3ffc7efeffd46,0xd3dbf7ffc7effffcc6,2,2,2,0xd3dbf7ffd7effffcc5,0xd3dbf7fff7fffffc85,2,0,0xd3ffd3ffc7ffeffcc6,0xf3ffd3ffc7ffeffcc5,2,
      0xd7ffd3ffc7ffeffcc5,0xdfffd7ffc7ffeffc85,2,0xdfffdfffc7ffeffc84,0xdfffffffc7ffeffc64,0xffffffffc7ffeffc63,2,2,0xd3ffd3ffd7ffeffcc5,0xd3ffd3fff7fffffc85,2,0,
      0x1c3cbd3ffc7efeffd46,0x1d3cbf7ffc7effffcc6,2,2,2,0x1d3cbf7ffd7effffcc5,0x1d3cbf7fff7fffffc85,2,0x1d3dbf7fff7fffffc84,2,0x3d3cbd3ffc7efeffd06,0x3f3cbd3ffc7efeffd05,
      0x3fbebf3ffe7efeffc85,2,0x3fbfbf3ffe7efeffc84,2,0x3fbebfbffe7efeffc84,0x3fbebffffe7efeffc64,0x3ffebffffe7efeffc63,0x3ffefffffe7efeffc43,0x3ffffffffe7efeffc42,0x3ffffffffe7ffeffc22,0x3fffffffff7ffeffc21,2,
      2,2,0x1c3dbc3ffc7efeffd46,0x1d3ffc3ffc7ffeffcc6,0x1f3ffc3ffc7ffeffcc5,2,0x1d7ffc3ffc7ffeffcc5,0x1dfffc7ffc7ffeffc85,2,2,2,0x1d3ffc3ffd7ffeffcc5,
      0x1d3ffc3fff7fffffc85,2,0x1d3ffd3fff7fffffc84,2,0x3d3dbc3ffc7efeffd06,0x3f3dbc3ffc7efeffd05,0x3fbfbe3ffe7efeffc85,2,0,2,2,2,
      0x4142c22fc7ffeffdad,0x4152c22fd7ffeffdab,0x5152c22ff7fffffd4b,0x7152c22ffffffffd49,0x7952c22ffffffffd29,2,0x27972e22ffffffffcc9,2,0x3fb72e22ffffffffcc6,0x3fb73e22ffffffffca6,2,0x3fbf2e22ffffffffca6,
      2,0x3fbf2e22ffffffffca6,2,0x27b7ae22ffffffffcc7,2,0x27bfae22ffffffffca7,0x2fbfae2affffffffca5,0,0x2fbfae2effffffffc85,0x2fbfae3effffffffc84,2,0x27972fa2ffffffffcc7,
      2,0x27972fe2ffffffffca7,0x27d72fe2ffffffffca6,0x27d76fe2ffffffffc86,0x27d7efe2ffffffffc85,0x27dfefe2ffffffffc65,2,0x5152d22ff7fffffd4a,0x5153f63ff7fffffcca,0x7153fe3ff7fffffcc8,0x7953fe3ff7fffffca8,2,
      2,0x5553fe3ff7fffffcc8,0x5d53fe3ff7fffffca8,2,2,0x15153f73ff7fffffcc8,0x15153f77ff7fffffca8,0x15153f7fff7fffffca7,0x151d3f7fff7fffffc87,0x1d3dbf7fff7fffffc84,2,2,
      2,0x35153f73ff7fffffca8,0x3f353f73ff7fffffca5,2,2,2,0x5153f73ff7fffffcc9,0x5153f77ff7fffffca9,0x5153f7fff7fffffca8,0x51d3f7fff7fffffc88,0xd3dbf7fff7fffffc85,2,
      2,2,0x17552d22ff7fffffd47,0x37d72f22ff7fffffcc7,2,2,2,0x37d72fa2ff7fffffcc6,2,0x17d56d62ff7fffffce7,2,0x17d5ed62ff7fffffce6,
      0x17dfed62ff7fffffca6,0x17ffed62ff7fffffca5,0x37ffed62ff7fffffc85,2,2,0x17d56de2ff7fffffce6,2,0x37553d22ff7fffffd07,2,0x37553d32ff7fffffd06,0x37553d37ff7fffffcc6,0x37553d3fff7fffffcc5,
      0x375d3d3fff7fffffca5,2,0,0x17553f63ff7fffffcc7,0x17553fe3ff7fffffcc6,0x17d53fe3ff7fffffca6,2,0x17553fe3ff7fffffcc6,0x17d53fe3ff7fffffca6,2,0x17553f73ff7fffffcc6,0x17553f77ff7fffffca6,
      0x17553f7fff7fffffca5,0x175d3f7fff7fffffc85,2,0x17553f73ff7fffffcc6,0x17553f77ff7fffffca6,0x17553f7fff7fffffca5,0x175d3f7fff7fffffc85,2,0x5176c23fd7ffeffd2b,0x737ec23fd7ffeffd28,0x7bfec23fd7ffeffce8,0xfbfec2bfd7ffeffce6,
      0x2fbfec2bfd7ffeffcc6,0x3fbfec2bfd7ffeffcc5,0x3fbffc2bfd7ffeffca5,2,0xfbfec2ffd7ffeffcc6,0xfbfec3ffd7ffeffcc5,0xfbffc3ffd7ffeffca5,2,2,0x273fec23fd7ffeffce8,0x2f3fec2bfd7ffeffce6,0x2fbfec2bfd7ffeffcc6,
      2,0x2f3fec2ffd7ffeffcc6,0x2f3fec3ffd7ffeffcc5,0x2f3ffc3ffd7ffeffca5,2,0x3f3fec23fd7ffeffce6,0x3f3ffc23fd7ffeffcc6,2,0x3fbfec23fd7ffeffcc6,2,2,0x557ec23fd7ffeffd29,
      0x5dfec23fd7ffeffce9,0xdffec2bfd7ffeffce6,0x2dffec2bfd7ffeffcc6,2,0x2dffec2bfd7ffeffcc6,2,0xdffec2ffd7ffeffcc6,0xdffec3ffd7ffeffcc5,0xdfffc3ffd7ffeffca5,2,2,0x5d7ec63fd7ffeffce9,
      2,0x5d7ede3fd7ffeffce7,0x5d7efe3fd7ffeffcc7,0x7d7efe3fd7ffeffcc6,0x27d7efe3ff7ffeffc86,2,2,2,0x17576d23fd7ffeffd27,2,0x17d76d63fd7ffeffce7,2,
      0x17d76de3fd7ffeffce6,2,0x37577d23fd7ffeffce7,2,0x37577d33fd7ffeffce6,0x37577d37fd7ffeffcc6,0x37577d3ffd7ffeffcc5,0x375f7d3ffd7ffeffca5,2,2,0x5176d33fd7ffeffd29,0x5177d37fd7ffeffce9,
      0x5177d3ffd7ffeffce8,0x51f7d3ffd7ffeffcc8,0xd3ffd3ffd7ffeffcc5,0x2d3ffd3ffd7ffeffca5,2,0xdbffd3ffd7ffeffca5,2,0x2dbffd3ffd7ffeffc85,2,2,0x15177d37fd7ffeffce8,0x35177d37fd7ffeffcc8,
      0x3f377d37fd7ffeffcc5,0x3fbf7d37fd7ffeffc85,2,2,2,0x3f3f7d37fd7ffeffca5,2,2,0x14352c32fc7ffeffda9,0x343f2c32fc7ffeffd49,2,0x363fac32fc7ffeffd47,
      0x36bfec32fc7ffeffd07,0x36ffec32fc7ffeffd06,0x37ffec72fc7ffeffcc6,2,2,2,0x37bfae32fe7ffeffcc7,2,2,2,2,0x3e3f2c32fc7ffeffd47,
      0x3ebf2c32fc7ffeffd27,2,0x3fbf2e32fe7ffeffcc7,2,2,2,2,0x15376c33fc7ffeffd29,0x1737ec33fc7ffeffd27,0x17bfec33fc7ffeffce7,2,2,
      2,0x1577ec33fc7ffeffd27,0x15ffec33fc7ffeffce7,2,2,0x15f7ec73fc7ffeffce7,2,2,2,0x15376d33fc7ffeffd28,2,0x35353c32fc7ffeffd49,
      0x3f353c32fc7ffeffd47,0x3fbd3c32fc7ffeffd07,2,2,0x3fb73e32fe7ffeffcc7,2,0x3fb7be32fe7ffeffcc6,2,2,2,2,0x35353d32fc7ffeffd48,
      0x35353f73fc7fffffcc8,0x37353ff3fc7fffffcc6,0x37b53ff3fc7fffffca6,2,2,0x35753ff3fc7fffffcc6,0x35f53ff3fc7fffffca6,2,2,0,0x35353f73fd7fffffcc7,0x35353f73ff7fffffca7,
      0x37353f73ffffffffca5,0x37b53f73ffffffffc85,2,2,0x14353c37fc7ffeffd49,0x14353c3ffc7ffeffd48,0x143d3c3ffc7ffeffd28,0x1c3dbc3ffc7ffeffd26,0x1cbffc3ffc7ffeffcc6,0x1cfffc3ffc7ffeffcc5,0x1dfffc7ffc7ffeffc85,2,
      2,0x1ebffc3ffc7ffeffcc5,2,2,0x3cbdbc3ffc7ffeffce6,0x3ebdbc3ffc7ffeffce5,2,2,0x14353d37fc7ffeffd48,0x15353f77fc7fffffcc8,0x17353ff7fc7fffffcc6,0x17b53ff7fc7fffffca6,
      2,2,0x15753ff7fc7fffffcc6,0x15f53ff7fc7fffffca6,2,2,2,0x15353f77fd7fffffcc7,0x15353f77ff7fffffca7,0x17353f77ffffffffca5,0x17b53f77ffffffffc85,2,
      2,0x14353d37fc7ffeffd48,0x15353f77fc7fffffcc8,0x17353ff7fc7fffffcc6,0x17b53ff7fc7fffffca6,2,2,0x15753ff7fc7fffffcc6,0x15f53ff7fc7fffffca6,2,2,2,
      0x15353f77fd7fffffcc7,0x15353f77ff7fffffca7,0x17353f77ffffffffca5,0x17b53f77ffffffffc85,2,2,0x41c6c26fc7efeffd6d,0xc3cec2efc7efeffd69,0x2c3eec2efc7efeffd29,0x2e3fec2efc7efeffd27,0x2f3fec2ffc7ffeffcc7,2,
      2,0x2f3fec2ffd7ffeffcc6,2,2,0x3e3eec2efc7efeffd27,0x3f3efc2efc7efeffce7,2,2,2,0xcbeec2efc7efeffd29,0xebfec2efc7efeffd27,0xfbfec2ffc7ffeffcc7,
      2,2,0xfbfec2ffd7ffeffcc6,2,2,2,0x2cbcec2efc7efeffd29,0x3ebcec2efc7efeffd27,0x3fbcfc2efc7efeffce7,2,2,2,
      2,0,0x143d6c36fc7efeffd69,0x343f6c36fc7efeffd29,0x363fec36fc7efeffd27,0x36bfec36fc7efeffd07,2,2,0x3e3f6c36fc7efeffd27,0x3ebf6c36fc7efeffd07,2,2,
      0x153f6c37fc7ffeffce9,0x173fec37fc7ffeffce7,0x17bfec37fc7ffeffcc7,2,2,2,0x153f6d37fc7ffeffce8,2,0x153f6c37fd7ffeffce8,2,0x353d7c36fc7efeffd09,0x3f3d7c36fc7efeffd07,
      0x3fbd7c36fc7efeffce7,2,2,2,0x353d7d36fc7efeffd08,2,0x143d7c37fc7efeffd29,0x143d7d37fc7efeffd28,2,0x143d7d37fc7efeffd28,2,0x45dec26fc7efeffd6a,
      0x4dfec26fc7efeffd2a,0x6ffec26fc7efeffd28,0x26ffec26fc7efeffd08,0x3effec26fc7efeffd06,0x3ffffc26fc7efeffcc6,2,2,0,2,2,0x55fec27fc7ffeffcea,0x77fec27fc7ffeffce8,
      0x277fec27fc7ffeffcc8,0x3f7fec27fc7ffeffcc6,0x3f7ffc27fc7ffeffca6,2,0x3fffec27fc7ffeffca6,2,2,2,0x55fed37fc7ffeffce8,0x55ffd37fc7ffeffcc8,0x155ffd37fc7ffeffcc7,0x355ffd37fc7ffeffca7,
      2,2,0x55fec27fd7ffeffce9,2,0x5ddec66fc7efeffd0a,2,2,0x5ddede6fc7efeffd08,0x5ddefe6fc7efeffce8,0x7ddefe6fc7efeffce7,2,2,
      0x41c6c3efc7efeffd6b,0,0x41c7c3ffc7efeffd2b,0x41d7d3ffc7efeffd29,2,0x51f7d3ffc7ffeffcc9,0x73ffd3ffc7ffeffcc6,0x7bffd3ffc7ffeffca6,2,0x273ffd3ffc7ffeffca6,2,2,
      2,0x51f7d3ffd7ffeffcc8,2,0x141c7d3ffc7efeffd29,2,0x351c7d3ffc7efeffce9,0x3f3c7d3ffc7efeffce6,0x3fbc7d3ffc7efeffcc6,2,2,0x3f3e7d3ffc7efeffcc6,2,
      2
    ] = some [] := by decide +kernel

private theorem chunk_25 :
    checkFlat 19 60 false 0x1000b08bf19bfbff 15 16 6 [
      0x1c442c22fc66feffdec,0x3ccc2c22fc66feffd8c,0x3eec2c22fc66feffd8a,0x3fee2e22fe66feffd0a,0x3fef2f22ff66feffd07,2,2,0x3fef2f22ff67ffffcc7,0x3fef2f22ff77ffffcc6,0x3fff2f22ff77ffffca6,0x3fff2f32ff77ffffca5,2,
      0,0x3fefae22fe66feffd08,2,2,0x3fee2fa2fe66feffd08,2,2,0x3fee2e22ffe6feffd08,0x3fee2e22ffe7ffffcc8,0x3fef2e22fff7ffffcc6,0x3fff2e22fff7ffffca6,0x3fff2e32fff7ffffca5,
      2,2,0x3fee2f22ffe7ffffcc7,2,0,0x3efe2c22fc66feffd4a,0x3eff2c32fc76feffd47,0x3fff6c33fc77feffcc7,2,2,0x3fff6d33fc77feffcc6,2,
      0x3fff6c33fd77feffcc6,2,0x3eff3c37fc76feffce7,2,0x3eff3d37fc76feffce6,2,0x3eff3d37fc76feffce6,2,0x3eff2c32fc77feffd27,0x3eff2c32fd77feffd26,0x3fff2c32ff77ffffcc6,2,
      0x3fff2d32ff77ffffcc5,2,0x3fff2d32ff77ffffcc5,2,0x3effac22fc66feffd48,0x3fffec23fc67feffcc8,0,0x3fffed23fd67feffcc6,2,2,0x3fffed33fc67feffcc6,2,
      2,0x3fffec23fd77feffcc6,0,2,2,0x3eccaca2fce6feffd88,0x3fceaea2fee6feffd08,2,2,0x3fceafa2fee6feffd07,2,0x3fceaea2ffe6feffd07,
      0x3fceaea2ffe7ffffcc7,2,0x3fceafa2ffe7ffffcc6,2,0x3eceeca2fce6feffd48,0x3ecfeca2fce6feffd47,0x3fdfeca3fce7feffcc7,2,2,2,2,2,
      0x3eccaee2fce6feffd48,0x3eccafe2fce6feffd47,0x3fccbfe3fce6ffffcc7,0x3fccbff3fce6ffffcc6,2,2,2,0x3fccbfe3fde6ffffcc6,2,0x3eccafe2fce6feffd47,0x3fccbfe3fce6ffffcc7,0x3fccbff3fce6ffffcc6,
      2,2,2,0x3fccbfe3fde6ffffcc6,2,0x3eccaca2fee6feffd68,0x3eccaca2ffe6feffd67,0x3fccaca2ffe7ffffd07,2,0x3fccada2ffe7ffffd06,2,2,
      0x3cecac2afc6efeffd88,0x3cfeac2afc6efeffd48,2,2,0x3ceeec2afc6efeffd48,0x3cefec2afc6efeffd47,0x3dffec2bfc6ffeffcc7,2,2,2,2,2,
      0x3cecac2efc6efeffd68,0x3cecac3efc6efeffd67,0x3cfcbc3ffc6efeffd07,2,0x3cfcbd3ffc6efeffd06,2,2,0,0x3d543c22fc66feffd6c,0x3f743c22fc66feffd6a,0x3ff63e22fe66feffcea,0x3ff6bea2fee6feffce7,
      2,0x3ff6bee2fee6feffcc7,0x3ff6bfe2fee6feffcc6,2,0,0x3ff7be22fe66feffce8,2,2,0x3ff63fa2fe66feffce8,2,2,0x3ff63e22ffe6feffce8,
      2,0,0x3f7e3c22fc66feffd2a,0x3f7ebc2afc6efeffd27,0x3ffefc2afc6efeffce7,0x3ffffc2afc6efeffce6,0x3ffffc2bfc6ffeffca6,2,2,2,0x3f7ebc2efc6efeffd07,0x3f7ebc3efc6efeffd06,
      0x3f7ebc3ffc6efeffce6,2,0,0x3f7fbc22fc66feffd28,0x3f7ffc23fc67feffcc8,0,0x3f7ffd33fc67feffcc6,0x3f7ffd37fc67feffca6,2,2,0x3f7ffc23fd77feffcc6,0,
      2,0x3ffffc22fc66feffce8,0,0x3ffffca2fce6feffce6,0x3ffffee2fce6feffca6,0x3fffffe2fce6feffca5,2,0x3fffffe2fce6feffca5,2,0x3ffffca2fee6feffcc6,0x3ffffca2ffe6feffcc5,0x3ffffca2ffe7ffffc85,
      2,0x3ffffda2ffe7ffffc84,2,0x3f553d22fd66feffd68,0x3fd73f22ff66feffce8,2,2,0x3fd73fa2ff66feffce7,2,2,0x3f577d23fd67feffce8,2,
      0x3f57fd23fd67feffce7,2,0x3f577d33fd67feffce7,0x3f577d37fd67feffcc7,0x3f577d3ffd67feffcc6,0x3f5f7d3ffd67feffca6,2,2,0x3f553f63fd66ffffce8,0x3f553fe3fd66ffffce7,0x3fd53fe3fd66ffffcc7,2,
      0x3f553fe3fd66ffffce7,0x3fd53fe3fd66ffffcc7,2,0x3f553f73fd66ffffce7,0x3f553f77fd66ffffcc7,0x3f553f7ffd66ffffcc6,0x3f5d3f7ffd66ffffca6,2,0,0x3f553d22ff67ffffd08,0x3f553d22ffe7ffffd07,0x3fd53d22ffe7ffffce7,
      2,2,0,0x3d753c32fc76feffd68,0x3d7f3c32fc76feffd28,2,2,0x3d777c33fc77feffce8,2,0x3d77fc33fc77feffce7,2,0x3d777d33fc77feffce7,
      2,0x3d777c33fd77feffce7,2,0x3d753c37fc76feffd28,0x3d753c3ffc76feffd27,0x3d7d3c3ffc76feffd07,2,0x3d753d37fc76feffd27,0x3d753f77fc76ffffcc7,2,0x3d753ff7fc76ffffcc6,0x3df53ff7fc76ffffca6,
      2,0x3d753f77fd76ffffcc6,2,0x3d753c32fc77feffd48,0x3d753c32fd77feffd47,0x3d753c32ff77ffffd07,2,0x3d753d32ff77ffffd06,0x3d753f73ff77ffffca6,2,0x3d753ff3ff77ffffca5,0x3df53ff3ff77ffffc85,
      2,0,0x3d543d32fc66feffd6a,0x3d543f73fc66ffffcea,0x3f543ff3fc66ffffce8,0x3fd43ff3fc66ffffcc8,0x3fd4bff3fce6ffffcc6,2,0x3fd4bff3fee6ffffca6,0x3fd4bff3ffe6ffffca5,0x3fd4bff3ffe7ffffc85,2,
      2,0x3d543ff3fc66ffffce9,0x3dd43ff3fc66ffffcc9,0x3fd4bff3fce6ffffcc6,2,2,0x3fd4bff3fee6ffffca6,0x3fd4bff3ffe6ffffca5,0x3fd4bff3ffe7ffffc85,2,0x3d553f73fc66ffffce9,2,
      0x3d543f73fd66ffffce9,2,0x3d543d37fc66feffd2a,0x3d543d3ffc66feffd29,0x3d5c3d3ffc66feffd09,0x3d7cbd3ffc6efeffd06,0x3d7ebd3ffc6efeffce6,2,0x3dfefd3ffc6efeffca6,0x3dfffd3ffc6efeffca5,0x3dfffd3ffc6ffeffc85,2,
      2,2,0,0x3d553d37fc66feffd29,0x3d577d37fc67feffcc9,0x3f77fd37fc67feffcc6,2,0x3f7ffd37fc67feffca6,2,2,0x3d57fd37fc67feffcc8,2,
      0x3d577d37fd77feffcc7,0,2,0x1dc46c62fc66feffd6c,0x1fc4ece2fce6feffd68,0x3fc6eee2fee6feffce8,0x3fe6eee2fee6feffce7,2,2,0x3fc6efe2fee6feffce7,2,0x3fc6eee2ffe6feffce7,
      2,0x1fceece2fce6feffd28,2,2,0x1fc4eee2fce6feffd48,0x1fc4efe2fce6feffd47,0x1fc4ffe3fce6ffffce7,0x1fc4fff3fce6ffffce6,0x1fd4fff7fce6ffffca6,0x1fd4fffffce6ffffca5,0x1fdcfffffce6ffffc85,2,
      2,2,0x1fc4ffe3fde6ffffce6,0x1fc4ffe3ffe7ffffca6,0,2,0x1fc4ece2fee6feffd48,0x1fc4ece2ffe6feffd47,0x1fc4ece2ffe7ffffd07,2,0x1fc4ede2ffe7ffffd06,0x1fc4ffe3ffe7ffffca6,
      0,0x1fc4fff3ffe7ffffca5,2,2,0x1fc56d62fd66feffd68,0x3fc76f62ff66feffce8,0x3fe76f62ff66feffce7,2,2,2,2,0x1fd76d63fd67feffce8,
      2,2,0x1fd76d73fd67feffce7,2,2,0x1fc57f63fd66ffffce8,2,0x1fc57f73fd66ffffce7,2,0x1fc57f73fd66ffffce7,2,0,
      0x1fc56d62ff67ffffd08,2,0x1fc56d62ff77ffffd07,0x1fd56d62ff77ffffce7,2,0,0x1dc5ec62fc66feffd6a,0x1dcfec62fc66feffd2a,0x1fefec62fc66feffd28,0x3fffec62fc66feffce8,0x3fffec72fc76feffce6,2,
      0x3fffec72fc77feffcc6,0x3fffec72fd77feffcc5,0x3fffec72ff77ffffc85,2,0x3fffed72ff77ffffc84,2,0,0x3fefee62fe66feffcc8,0,0x3fefefe2fe66feffcc6,2,0,
      0x3fefee62ffe6feffcc6,2,0,0x1defec6afc6efeffd27,0x3dffec6afc6efeffce7,2,0x3fffec6afc6efeffce6,0x3fffee6afe6efeffca6,2,2,0x1defec6efc6efeffd07,0x1defec7efc6efeffd06,
      0x1dfffc7ffc6efeffca6,0x1dfffd7ffc6efeffca5,2,0x1dfffd7ffc6efeffca5,2,0x1dfffc7ffc7efeffca5,0x1dfffc7ffc7ffeffc85,0x1dfffc7ffd7ffeffc84,2,0,0x1dd7ec63fc67feffcea,0x1ff7ec63fc67feffce8,
      2,2,0x1df7ec73fc77feffce7,2,2,0,0x1dd7ed73fc67feffce8,2,2,0x1dd7ec63fd77feffce8,0,2,
      0x1dc46de2fc66feffd6a,0x1dc46fe2fc66feffd4a,0x1fc46fe2fc66feffd49,0x3fc66fe2fe66feffce9,0x3fe66fe2fe66feffce8,0x3ffe6fe2fe66feffca8,0x3fff6ff2fe76feffca5,2,2,0x3fff6ff2fe77feffc85,0x3fff6ff2ff77feffc84,2,
      0x3ffeefeafe6efeffca5,0,0x3ffeefeefe6efeffc85,0x3ffeeffefe6efeffc84,2,0,0x3fe7efe2fe66feffce6,2,0x3fefefe2fe66feffcc6,2,0x3fffefe2fe66feffca6,2,
      2,0x3fc66fe2ffe6feffce7,0x3fc66fe2ffe7ffffca7,0x3fc76fe2fff7ffffca5,0x3fd76fe2fff7ffffc85,2,2,0,0,0x1dc47fe3fc66ffffcea,0x1fc47fe3fc66ffffce9,2,
      0x1dc47ff3fc66ffffce9,2,0x1dc57ff3fc66ffffce8,2,2,0x1dc47fe3fd66ffffce9,2,0x1c5c6c26fc66feffd6c,0x1c7cec2efc6efeffd68,0x3c7eec2efc6efeffd28,2,0x3e7eec2efc6efeffd27,
      2,0x1cfeec2efc6efeffd28,2,2,0,0,0x1c7d6c36fc76feffd68,0x3c7f6c36fc76feffd28,2,0x3e7f6c36fc76feffd27,2,0x1d7f6c37fc77feffce8,
      2,2,0x1d7f6d37fc77feffce7,2,0x1d7f6c37fd77feffce7,2,0x1c7d7c37fc76feffd28,0x1c7d7d37fc76feffd27,2,0x1c7d7d37fc76feffd27,2,0x1c7d6c36fc77feffd48,
      0x1c7d6c36fd77feffd47,0x1d7d6c36ff77ffffce7,2,0x1d7d6d36ff77ffffce6,2,2,0x1c5dec26fc66feffd6a,0x1cdfec26fc66feffd2a,0x1effec26fc66feffd28,2,2,0x1edfeca6fce6feffd27,
      2,0x1edfeee6fce6feffce7,0x1edfefe6fce6feffce6,2,0x1edfefe6fce6feffce6,2,0x1edfeca6fee6feffd07,0x1edfeca6ffe6feffd06,0x1fdfeca6ffe7ffffca6,2,0x1fdfeda6ffe7ffffca5,2,
      0x1fdfeda6ffe7ffffca5,2,0x1d5fec27fc67feffcea,0x1f7fec27fc67feffce8,2,2,0x1f5fed27fd67feffce7,2,2,2,0x1d5fed37fc67feffce8,2,
      2,0x1d5fec27fd77feffce8,0,2,0x1c5c6c3efc66feffd6a,0,0x1c5c7c3ffc66feffd2a,0x1c5d7d3ffc66feffd28,2,0x1d5f7d3ffc67feffcc8,2,0x1f5f7d3ffd67feffcc6,
      2,2,0x1d5f7d3ffd77feffcc6,0,2,0x1c5c7d3ffc66feffd29,2
    ] = some [] := by decide +kernel

private theorem chunk_26 :
    checkFlat 20 28 true 0x2000a08bb2abfbff 19 14 5 [
      0xc002822fceefeffdee,0x1c002822fdfefeffdeb,0x1d002822ffffffffd6b,0x1f002822ffffffffd6a,0x3f822a22ffffffffcea,0x3fc2aaa2ffffffffce7,2,2,0x3fc2aae2ffffffffcc7,2,0x3fa22a22ffffffffce9,2,
      0x3fa3aa22ffffffffce7,2,2,2,0x3f822ba2ffffffffce8,2,0x3f822be2ffffffffcc8,0x3fc22fe2ffffffffcc6,2,0x3fc26fe2ffffffffca6,2,0x1d012822ffffffffd6a,
      0x1d136823ffffffffcea,0x1f33e823ffffffffce7,2,2,2,0x1d57e823ffffffffce7,2,2,2,0x1d376833ffffffffce7,2,2,
      2,0x1d136933ffffffffce8,2,2,0x1d002922ffffffffd6a,0x1d003b63ffffffffcea,0x1f003be3ffffffffce8,0x1f803be3ffffffffcc8,0x1fc0bbe3ffffffffcc6,0x1fc0fbe3ffffffffca6,2,2,
      2,0x1d403fe3ffffffffce7,0x1dc03fe3ffffffffcc7,2,0x1d403fe7ffffffffcc7,2,2,0x1d003f73ffffffffce8,0x1d003f77ffffffffcc8,0x1d043f7fffffffffcc6,0x1d0c3f7fffffffffca6,2,
      2,2,0x1d013b73ffffffffce8,2,2,2,0x1c102822fdfffeffdab,0x1c112822fdfffeffdaa,0x1d136823fdfffeffd2a,0x1f33e823fdfffeffd27,0x1fbbe823fdfffeffce7,2,
      2,0x3f3be823fdfffeffce7,2,0,2,0x1d57e823fdfffeffd27,0x1ddfe823fdfffeffce7,2,2,0x1d5fe827fdfffeffce7,2,2,
      0x1dd7e863fdfffeffce7,2,2,0x1f536923fdfffeffd27,2,0x1fd36963fdfffeffce7,2,2,2,0x1d136933fdfffeffd28,0x1d137937fdfffeffce8,2,
      0x1d137d37fdfffeffce7,0x1d137d77fdfffeffcc7,0x1d537df7fdfffeffcc5,0x1dd37ff7fdfffeffc85,0x1fd37ff7fdfffeffc84,2,2,0x1dd37df7fdfffeffca5,2,2,2,0x3d103822fdfefeffd6b,
      0x3f303822fdfefeffd69,0x3fb23a22fffefeffce9,2,0x3fb3ba22fffefeffce7,2,2,0x3fb23ba2fffefeffce7,2,0x3fb23be2fffefeffcc7,2,0,0x3f3a3822fdfefeffd29,
      2,0x3f3bb822fdfefeffd27,0x3f3bf823fdfffeffcc7,2,2,0,0x3fbbf822fdfefeffce7,2,2,2,2,0x3d103d32fdfefeffd68,
      0x3d103d76fdfefeffd28,2,2,0x3d103f73fdfeffffce8,2,2,0x3d113f73fdfeffffce7,2,0,0x3d103d37fdfefeffd28,2,0x3d113d37fdfefeffd27,
      0x3d137d37fdfffeffcc7,2,2,0,0xc402822fdeefeffdec,0xd402822ffefffffd6c,0xf402822ffefffffd6b,0x2fc22a22ffefffffceb,0x2fc2aaa2ffefffffce9,2,0x2fc2aae2ffefffffcc9,0x2fc2afe2ffefffffcc7,
      2,2,0x3fe22a22ffefffffce9,2,2,0x2fe3aa22ffefffffce8,2,2,2,0x2fc22ba2ffefffffce9,2,0x2fc22be2ffefffffcc9,
      0x2fc22fe2ffefffffcc8,2,0xd412822ffffffffd6a,0xd512822ffffffffd4a,2,0xd536823ffffffffcea,0xf73e823ffffffffce7,2,2,2,0xd57e823ffffffffce8,2,
      2,2,0xd536933ffffffffce8,2,2,0xd402922ffefffffd6b,0xd403b63ffefffffceb,0xf403be3ffefffffce9,0xfc03be3ffefffffcc9,0xfc0bbe3ffefffffcc8,2,2,
      0xd403fe3ffefffffce9,0xdc03fe3ffefffffcc9,0xfc0bfe3ffefffffcc7,2,2,0xd403fe7ffefffffcc9,0xd443fffffefffffcc6,0xd4c3fffffefffffca6,2,0xd543fffffefffffca6,2,2,
      0x1d403f73ffefffffce8,0x1d403f77ffefffffcc8,0x1d443f7fffefffffcc6,0x1d4c3f7fffefffffca6,2,2,2,2,0xd413b73ffefffffce9,2,2,0x1f412922ffefffffd68,
      0x3fc32b22ffefffffce8,2,0x3fe32b22ffefffffce7,2,2,0x3fc32ba2ffefffffce7,0x3fc32be2ffefffffcc7,0x3fc32fe2ffefffffcc6,2,0x3f513922ffefffffd08,0x3f713922ffefffffd07,0x3f7b3922ffefffffcc7,
      2,0x3f7bb922ffefffffcc6,2,2,2,0x1f536923ffefffffce8,2,2,2,0x1f536933ffefffffce7,2,0x1f413b63ffefffffce8,
      0x1f413be3ffefffffce7,0x1fc13be3ffefffffcc7,0x1fc1bbe3ffefffffcc6,2,2,2,0x1f413b73ffefffffce7,2,0xdc06862fdeefeffd6c,0xfc0e8e2fdeefeffd69,0x2fc2eae2ffeefeffce9,0x3fe2eae2ffeefeffce7,
      2,2,0x2fe3eae2ffeefeffce7,2,2,0x2fc2ebe2ffeefeffce8,2,0,0xfcae8e2fdeefeffd29,0xfebe8e2fdeefeffd27,0xffbe8e3fdeffeffcc7,2,
      2,2,0x2ffbe8e2fdeefeffce7,2,0x3ffbe8e2fdeefeffce6,0x3ffbf8e2fdeefeffcc6,2,2,0xfc0eae2fdeefeffd49,0xfc0ebe2fdeefeffd48,0xfc0fbe3fdeeffffce8,2,
      0xfc1fbf3fdeeffffce6,0xfd1fbf7fdeeffffca6,2,2,2,0,0x1fc16962fdeefeffd68,0x3fc36b62ffeefeffce8,0x3fe36b62ffeefeffce7,2,2,2,
      0,0x3fd17962fdeefeffd08,0x3ff17962fdeefeffd07,0x3ffb7962fdeefeffcc7,2,2,2,2,0x1fd36963fdeffeffce8,2,2,0x1fd36973fdeffeffce7,
      2,2,0x1fc17b63fdeeffffce8,2,2,0x1fc17b73fdeeffffce7,2,0,0xdc5e862fdeefeffd69,0xdcfe862fdeefeffd29,0xfefe862fdeefeffd27,0x2fffe862fdeefeffce7,
      2,0x3fffe862fdeefeffce6,0x3ffff862fdeefeffcc6,2,0x2fefea62ffeefeffcc7,0x3fefea62ffeefeffcc6,2,2,0,0xdefe86afdeefeffd27,0x2dffe86afdeefeffce7,2,
      2,0xdefe86efdeefeffd07,2,0xdd7e863fdeffeffce9,0xff7e863fdeffeffce7,2,2,2,0xdd7e973fdeffeffce7,2,2,2,
      0xddde866fdeefeffd09,0xdfde86efdeefeffd07,0x2dffe86efdeefeffcc7,0x2fffe86efdeefeffcc6,2,2,0,2,2,0xdc06de2fdeefeffd69,0xdc06fe2fdeefeffd49,0xfc06fe2fdeefeffd48,
      0x2fc26fe2ffeefeffce8,0x3fe26fe2ffeefeffce6,0x3ff27fe2ffeefeffca6,2,0x3ff27ff2ffeefeffca5,2,0x3ffa6fe2ffeefeffca6,2,2,2,0,0xdc07fe3fdeeffffce9,
      0xfc07fe3fdeeffffce8,2,0x1dc07ff3fdeeffffce7,2,2,0xdc17ff3fdeeffffce7,2,2,0,0xdc07de6fdeefeffd29,0x1dc07df6fdeefeffd27,0x1dd07df7fdeefeffce7,
      0x1dd17df7fdeefeffce6,0x1dd37df7fdeffeffca6,2,2,2,0x3dd07df6fdeefeffce7,2,2,2,0xc042822fcfefeffdec,0xc142822fcfffeffdac,0xc152822fdfffeffdaa,
      0xd152822ffffffffd4a,0xf152822ffffffffd49,0x2f972a22ffffffffcc9,0x2fd7aaa2ffffffffcc6,2,2,0x2fd7aae2ffffffffca6,2,0x3fb72a22ffffffffcc7,0x3fb73a22ffffffffca7,2,0x3fbf2a22ffffffffca7,
      0x3fbfaa2affffffffca5,0x3fbfea2affffffffc85,0x3fffea2affffffffc84,0x3fffea6affffffffc64,2,0x3fbfaa2effffffffc85,2,0x2fb7aa22ffffffffcc7,2,0x2fbfaa22ffffffffca7,0x2fbfaa2affffffffca6,0x2fbfaa2effffffffc86,
      0x2fbfae3effffffffc84,2,2,0x2f972ba2ffffffffcc7,2,0x2f972be2ffffffffca7,0x2fd72fe2ffffffffca5,2,0x2fd76fe2ffffffffc85,0x2fd7efe2ffffffffc84,0x2fdfefe2ffffffffc64,2,
      0xd152922ffffffffd49,0xd153b63ffffffffcc9,0xf153be3ffffffffcc7,0xf953be3ffffffffca7,0xfd5bbe3ffffffffca5,2,2,2,0xd553fe3ffffffffcc6,0xdd53fe3ffffffffca6,2,0xd553fe7ffffffffca6,
      2,2,0x1d153f73ffffffffcc6,0x1d153f77ffffffffca6,0x1d153f7fffffffffca5,0x1d1d3f7fffffffffc85,2,0x1d153f77ffffffffca6,0x1d153f7fffffffffca5,0x1d1d3f7fffffffffc85,2,0x3d153f73ffffffffca6,
      2,0xd153b73ffffffffcc8,0xd153b77ffffffffca8,0xd153f7fffffffffca6,0xd1d3f7fffffffffc86,0xd3dbf7fffffffffc84,2,2,0,2,0xd176823fdfffeffd2a,0xf37e823fdfffeffd27,
      0xfbfe823fdfffeffce7,0xfbfe82bfdfffeffce6,0xfbfe82ffdfffeffcc6,2,2,0x2f3fe823fdfffeffce7,0x2f3fe82bfdfffeffce6,0x2f3fe82ffdfffeffcc6,2,0x3f3fe823fdfffeffce6,0x3f3ff823fdfffeffcc6,2,
      2,0xd57e823fdfffeffd28,0xddfe823fdfffeffce8,0xdffe82bfdfffeffce6,0x2dffe82bfdfffeffcc6,2,0xdffe82ffdfffeffcc6,2,0xfdfe8a3fdfffeffce6,2,0xfdfeae3fdfffeffca6,2,
      0xfdfebe3fdfffeffca5,2,0xdd7e863fdfffeffce8,0xfd7e8e3fdfffeffce6,2,0xfd7eae3fdfffeffcc6,0xfd7ebe3fdfffeffcc5,0xfd7fbe3fdffffffc85,2,0,2,2,
      0xd176933fdfffeffd28,0xd177937fdfffeffce8,0xd177d3ffdfffeffce6,0xd1f7d3ffdfffeffcc6,2,0xd177d7ffdfffeffcc6,2,0x1d177d37fdfffeffce6,0x1d177d77fdfffeffcc6,2,0x3d177d37fdfffeffcc6,2,
      2,0x1c352832fcfffeffda8,0x3c3f2832fcfffeffd48,2,2,0x3e3f2832fcfffeffd47,0x3fbf2a32fefffeffcc7,2,2,2,0x3fbf2a32fffffeffcc6,0x3fbf2a32ffffffffca6,
      0x3fbf2b32ffffffffca5,2,0x1d376833fcfffeffd28,2,2,2,0x1d376933fcfffeffd27,2,0x3d353832fcfffeffd48,0x3f353832fcfffeffd47,0x3fb73a32fefffeffcc7,2,
      0x3fb7ba32fefffeffcc6,2,2,0x3fb73a32fffffeffcc6,0x3fb73a32ffffffffca6,0x3fb73b32ffffffffca5,2,2,2,0x1c353837fcfffeffd48,2,0x1c353937fcfffeffd47,
      0x1d353b77fcffffffcc7,2,2,2,0x1d353b77fdffffffcc6,0x1d353b77ffffffffca6,0x1f353b77ffffffffca5,2,2,0xc1c6826fcfefeffd6c,0xc3ce82efcfefeffd69,0x2c3ee82efcfefeffd29,
      0x2e3fe82efcfefeffd27,0x2f3fe82ffcfffeffcc7,2,2,0x2f3fe82ffdfffeffcc6,2,2,0x3e3ee82efcfefeffd27,0x3f3ef82efcfefeffce7,2,2,2,
      0xcbee82efcfefeffd29,0xebfe82efcfefeffd27,0xfbfe82ffcfffeffcc7,2,2,0xfbfe82ffdfffeffcc6,2,2,2,0,0x1c3d6836fcfefeffd68,0x3c3f6836fcfefeffd28,
      2,0x3e3f6836fcfefeffd27,2,0x1d3f6837fcfffeffce8,2,2,0x1d3f6937fcfffeffce7,2,0x1d3f6837fdfffeffce7,2,0x3d3d7836fcfefeffd08,0x3f3d7836fcfefeffd07,
      2,2,2,0x1c3d7837fcfefeffd28,0x1c3d7937fcfefeffd27,2,2,0xc5de826fcfefeffd69,0xcdfe826fcfefeffd29,0xeffe826fcfefeffd27,0x2effe826fcfefeffd07,0x3effe826fcfefeffd06,
      0x3ffff826fcfefeffcc6,2,2,2,0xedfe8a6fcfefeffd27,2,0xedfeae6fcfefeffce7,2,0xedfebe6fcfefeffce6,2,0xd5fe827fcfffeffce9,0xf7fe827fcfffeffce7,
      0x2f7fe827fcfffeffcc7,0x3f7fe827fcfffeffcc6,0x3f7ff827fcfffeffca6,2,2,2,0xd5fe937fcfffeffce7,0xd5ff937fcfffeffcc7,2,2,0xd5fe827fdfffeffce8,2,
      0xddde866fcfefeffd09,0xfdde8e6fcfefeffd07,2,0xfddeae6fcfefeffce7,0xfddebe6fcfefeffce6,2,2,2,0xc1c6c3efcfefeffd69,0,0xc1c7c3ffcfefeffd29,0xc1d7d3ffcfefeffd27,
      2,0xd1f7d3ffcfffeffcc7,2,2,0xd1f7d3ffdfffeffcc6,2,0x1c1c7d3ffcfefeffd27,2,0x3d1c7d3ffcfefeffce7,2,2,0xc1c7c7efcfefeffd29,
      0x1c1c7d7efcfefeffd27,2,0x3d1c7d7efcfefeffce7,2,2,2,0x1c442c22fceefeffdea,0x3d543c22fceefeffd6a,0x3f743c22fceefeffd68,0x3ff63e22feeefeffce8,2,2,
      2,0x3ff63e22ffeefeffce7,2,0x3f7e3c22fceefeffd28,2,2,2,2,0x3d543d32fceefeffd68,0x3d543f73fceeffffce8,2,0x3d543ff3fceeffffce7,
      0x3dd43ff3fceeffffcc7,2,0x3d553f73fceeffffce7,2,0x3d543f73fdeeffffce7,2,0x3d543d37fceefeffd28,0x3d543d3ffceefeffd27,0x3d5c3d3ffceefeffd07,2,0x3d553d37fceefeffd27,0x3d577d37fceffeffcc7,
      2,0x3d57fd37fceffeffcc6,2,2,0x1dc46c62fceefeffd6a,2,2,0x1dc5ec62fceefeffd68,0x1dcfec62fceefeffd28,2,2,0x1dd7ec63fceffeffce8,
      2,2,2,2,0x1dc46de2fceefeffd68,0x1dc46fe2fceefeffd48,0x1fc46fe2fceefeffd47,0x3fc66fe2feeefeffce7,0x3fe66fe2feeefeffce6,0x3ffe6fe2feeefeffca6,2,2,
      2,0x3fc66fe2ffeefeffce6,0x3fc66fe2ffefffffca6,2,0,0x1dc47fe3fceeffffce8,0x1fc47fe3fceeffffce7,2,0x1dc47ff3fceeffffce7,2,2,0x1dc47fe3fdeeffffce7,
      2,0x1c5c6c26fceefeffd6a,2,2,0x1c5dec26fceefeffd68,0x1cdfec26fceefeffd28,2,2,0x1d5fec27fceffeffce8,2,2,2,
      2,0x1c5c6c3efceefeffd68,0,0x1c5c7c3ffceefeffd28,2,0x1c5c7d3ffceefeffd27,2,0x1c443c66fceefeffd8a,0x1c443d76fceefeffd88,0x1d443f77fceeffffd08,2,0x1d453f77fceeffffd07,
      2,2,0x1d443f77fdeeffffd07,0x1d443f77ffefffffcc7,0x1f443f77ffefffffcc6,2,2,0x1c543d77fceefeffd48,0x1c553d77fceefeffd47,0x1d577d77fceffeffcc7,2,0x1d57fd77fceffeffcc6,
      2,2,2,2,0x1c443de6fceefeffd88,0x1cc43fe6fceefeffd48,0x1ec43fe6fceefeffd47,0x3fc63fe6feeefeffcc7,2,0x3fe63fe6feeefeffcc6,2,2,
      0x3fc63fe6ffeefeffcc6,2,2,0x1d443fe7fceeffffd08,0x1f443fe7fceeffffd07,2,2,2,0x1d443fe7fdeeffffd07,0x1d443fe7ffefffffcc7,0x1f443fe7ffefffffcc6,2,
      2,0x1c443c7efceefeffd88,0x1c4c3c7efceefeffd68,2,0x1c543c7ffceefeffd48,2,2
    ] = some [] := by decide +kernel

private theorem chunk_27 :
    checkFlat 20 25 true 0x2000a08bb2abfbff 19 14 5 [
      0x8802822eeeafeffe0e,0x8c02822efeafeffe0c,0x9c02822ffebffffd8c,0x19c02822fffbffffd8a,0x19d02822ffffffffd4a,0x19d42822ffffffffd49,0x1ddc6826ffffffffcc9,0x1dfce82effffffffcc6,2,0x1dfee82effffffffca6,2,0,
      0x1ddde826ffffffffcc7,0x1ddfe826ffffffffca7,0x1fffe826ffffffffca5,2,2,2,0x1ddc6c26ffffffffcc8,2,0x1ddc6c3effffffffcc6,0,2,2,
      2,0x3dd03822fffbffffd0a,0x3ff03822fffbffffd08,0x3ff23a22fffbffffcc8,0x3ff3ba22fffbffffcc6,2,2,0x3ff23ba2fffbffffcc6,2,0x3ff23be2fffbffffca6,0x3ff23fe2fffbffffca5,0x3ff23fe6fffbffffc85,
      2,0x3ffa3822fffbffffcc8,2,0x3ffbb822fffbffffcc6,2,0x3ffbf822fffbffffca6,0x3ffff822fffbffffca5,2,0x3dd43c22fffbffffd08,2,0x3dd43c66fffbffffcc8,0x3dd43de6fffbffffcc6,
      0x3dd43fe6fffbffffca6,0x3fd43fe6fffbffffca5,0x3fd63fe6fffbffffc85,2,2,0x3dd43c7efffbffffcc6,0x3ddc3c7efffbffffca6,2,0x3dd43c7ffffbffffca6,2,2,0x3dd03d32fffbffffd07,
      0x3dd03d76fffbffffcc7,0x3dd03df6fffbffffcc6,0x3dd03ff6fffbffffca6,0x3fd03ff6fffbffffca5,0x3fd23ff6fffbffffc85,2,2,2,0x3dd03d37fffbffffcc7,2,0x3dd13d37fffbffffcc6,2,
      0x9c12822fffbffffd8a,0x9d12822ffffffffd4a,0x9d52822ffffffffd49,0xddd6826ffffffffcc9,0xdfde82effffffffcc6,2,0xdffe82effffffffca6,0xfffe82effffffffca5,2,0,0xddde826ffffffffcc8,0xddfe826ffffffffca8,
      0xfffe826ffffffffca6,0x2fffe826ffffffffc86,0x3fffe826ffffffffc85,0x3ffff826ffffffffc65,2,2,0x1ddd6c26ffffffffcc7,2,2,0xddd6c3effffffffcc6,0,2,
      2,2,0x9d36823fffbffffd0a,0xbf3e823fffbffffd07,0xbfbe823fffbffffce7,2,0x2bfbe823fffbffffcc7,2,0x3bfbe823fffbffffcc6,2,0x2bf3ea23fffbffffcc7,0x3bf3ea23fffbffffcc6,
      2,2,0x9d7e823fffbffffd08,0x9dfe823fffbffffce8,0x9ffe82bfffbffffce6,0x29ffe82bfffbffffcc6,2,0x9ffe82ffffbffffcc6,2,2,2,0x9d36933fffbffffd08,
      0x9d37937fffbffffcc8,2,0x19d37d37fffbffffcc6,2,2,2,0x9c02922ffebffffd8b,0x9c03b63ffebffffd0b,0xbc03be3ffebffffd09,0,0x2bc23be3ffebffffcc9,0x3be23be3ffebffffcc7,
      2,2,0x2be3bbe3ffebffffcc6,2,2,2,0x9c03fe3ffebffffd09,0,0xdc03fe7ffebffffcc9,0xdc43fffffebffffcc6,0xdcc3fffffebffffca6,2,
      0xdd43fffffebffffca6,2,2,0x1dc43fe7ffebffffcc7,2,2,0x19c03f73ffebffffd08,0x1dc03f77ffebffffcc8,0x1dc43f7fffebffffcc6,0x1dcc3f7fffebffffca6,2,2,
      0x1dc43f77ffebffffcc7,2,0x19d03f77ffebffffcc8,0x19d43f7fffebffffcc6,0x19dc3f7fffebffffca6,2,2,2,2,0x9c13b73ffebffffd09,0x9d13b77ffebffffcc9,0x9d53f7fffebffffcc6,
      0x9dd3f7fffebffffca6,2,0xdd53f7fffebffffca6,0x1dd53f7fffebffffca5,0x3dd53f7fffebffffc85,2,2,2,2,0x1bc12922ffebffffd88,0x3bc32b22ffebffffd28,0x3be32b22ffebffffd27,
      0x3bfb2b22ffebffffce7,2,2,2,0x3bc32ba2ffebffffd27,0x3bc32be2ffebffffd07,0x3bc32fe2ffebffffd06,0x3fc33fe6ffebffffca6,0x3fc33ff6ffebffffca5,2,2,0x3fc73fe6ffebffffca5,
      2,0x3fd13922ffebffffd08,0x3ff13922ffebffffd07,0x3ffb3922ffebffffcc7,2,0x3ffbb922ffebffffcc6,0x3ffbf922ffebffffca6,0x3ffff922ffebffffca5,2,2,2,2,
      0x1bd36923ffebffffd08,2,2,2,0x1bd36933ffebffffd07,0x1bd37937ffebffffcc7,2,0x1bd37d37ffebffffcc6,2,0x1bc13b63ffebffffd08,2,2,
      2,0x1bc13b73ffebffffd07,0x1bd13b77ffebffffcc7,2,2,0xdc06862efeafeffd8c,0x1fc16962efeafeffd88,0x3fc36b62efeafeffd28,0x3fe36b62efeafeffd27,0x3ffb6b62efeafeffce7,2,2,
      2,2,0x3fd17962ffeafeffd08,0x3ff17962ffeafeffd07,0x3ffb7962ffeafeffcc7,2,2,2,2,0x3fd17962fffafeffd07,0x3fd17962fffffeffcc7,0x3fd57962fffffeffcc6,
      2,0,0x1fd36963efebfeffd08,2,2,0x1fd36973efebfeffd07,0x1fd37977efebfeffcc7,2,2,0x1fd36963effbfeffd07,0x1fd36963fffffeffcc7,0x1fd76963fffffeffcc6,
      2,0,0x1fc17b63efeaffffd08,2,2,0x1fc17b73efeaffffd07,0x1fd17b77efeaffffcc7,2,2,0,0x1dc46c62efeafeffd89,0x3dd47c62ffeafeffd09,
      0x3ff47c62ffeafeffd07,0x3ff67e62ffeafeffcc7,2,2,0x3ffe7c62ffeafeffcc7,2,2,2,0x3dd47d72ffeafeffd07,2,0x3dd47d77ffeafeffcc7,0x3dd47d7fffeafeffcc6,
      0x3ddc7d7fffeafeffca6,2,0x3dd57d77ffeafeffcc6,2,0x3dd47c62fffafeffd08,0x3dd47c62fffffeffcc8,0,0x3dd57c62fffffeffcc7,2,0x1ddc6c66efeefeffd09,2,2,
      0x1ddc6c7eefeefeffd07,0,0x1ddc7c7fefeefeffcc7,2,0x1ddc7d7fefeefeffcc6,2,0x1ddc6c66effefeffd08,0x1ddc6c66fffffeffcc8,0x1ddd6c66fffffeffcc7,2,0,0x1dc47c66efeafeffd49,
      0x1dc47d76efeafeffd47,0x1dc47f77efeaffffce7,2,0x1dc57f77efeaffffce6,2,0,0x1dd47d77efeafeffd07,0x1dd57d77efeafeffd06,0x1dd77d77efebfeffcc6,2,0x1dd77d77effbfeffcc5,2,
      2,0x1dc47c7eefeafeffd47,0x1dcc7c7eefeafeffd27,2,0x1dd47c7fefeafeffd07,2,2,0xdc5e862efeafeffd89,0xdcfe862efeafeffd49,0xfefe862efeafeffd47,0x2fffe862efeafeffd07,2,
      0x3fffe862efeafeffd06,0x3ffff862ffeafeffcc6,2,0x3ffff862fffafeffcc5,2,0x2fefea62efeafeffd07,0x3fefea62efeafeffd06,0x3ffffa62ffeafeffca6,2,2,0x3ffffa62fffafeffca5,2,
      2,0xdefe86aefeafeffd47,0x2dffe86aefeafeffd07,2,2,0xdefe86eefeafeffd27,2,0xdd7e863efebfeffd09,0xff7e863efebfeffd07,0x2fffe863efebfeffcc7,0x2fffe86befebfeffcc6,0x2fffe86fefebfeffca6,
      2,0x3fffe863efebfeffcc6,2,0x2ff7ea63efebfeffcc7,0x3ff7ea63efebfeffcc6,2,2,2,0xdd7e973efebfeffd07,0xdd7f977efebfeffcc7,2,2,
      2,0xdd7e863effbfeffd08,0xdd7e863fffffeffcc8,0,0x1dd7e863fffffeffcc7,2,0xddde866efeefeffd09,0xdfde86eefeefeffd07,0x2dffe86eefeefeffcc7,0x2fffe86eefeefeffcc6,0x2fffea6eefeefeffca6,2,
      2,0,2,2,0xddde866effefeffd08,0xddde866fffffeffcc8,0,0x1ddde866fffffeffcc7,2,0xdc06de2efeafeffd89,0xdc06fe2efeafeffd69,0xfc06fe2efeafeffd68,
      0x2fc26fe2efeafeffd28,0x3fe26fe2efeafeffd26,0x3ff27fe2ffeafeffcc6,2,0x3ff27ff2ffeafeffcc5,0x3ff27ff7ffeafeffc85,2,0x3ff37ff7ffeafeffc84,0x3ff37ff7ffebfeffc64,0x3ff37ff7fffbfeffc63,0x3ff37ff7fffffeffc43,0x3ff77ff7fffffeffc42,
      0x3fff7ff7fffffeffc22,2,0x3ff27fe2fffafeffcc5,0x3ff27fe2fffffeffc85,0x3ff67fe2fffffeffc84,2,0x3ff37fe2fffffeffc84,0x3ff37fe3fffffeffc64,0x3ff37ff3fffffeffc63,0x3ff37ff7fffffeffc43,2,0x3ffa6fe2efeafeffce6,
      2,2,2,0xdc07fe3efeaffffd09,0xfc07fe3efeaffffd08,0x2fc27fe3efeaffffcc8,0x3fe27fe3efeaffffcc6,2,2,2,0x1dc07ff3efeaffffd07,0x1dd07ff7efeaffffcc7,
      2,2,2,0xdc17ff3efeaffffd07,0xdd17ff7efeaffffcc7,2,2,2,0,0xdc07de6efeafeffd49,0x1dc07df6efeafeffd47,0x1dd07df7efeafeffd07,
      0x1dd17df7efeafeffd06,0x1dd37df7efebfeffcc6,2,0x1dd37df7effbfeffcc5,0x1dd37df7fffffeffc85,0x1dd77df7fffffeffc84,0x1ddf7df7fffffeffc64,2,0,2,0x3dd07df6ffeafeffce7,2,
      2,0x3dd07df6fffafeffce6,0x3dd07df6fffffeffca6,0x3dd47df6fffffeffca5,0x3ddc7df6fffffeffc85,2,0x3dd17df6fffffeffca5,2,2,0xa802822efeafeffe0c,0xb802822ffebffffd8c,0x1b802822fffbffffd8a,
      0x1b902822ffffffffd4a,0x1b942822ffffffffd49,0x1f9c6826ffffffffcc9,0x1fbce82effffffffcc6,2,0x1fbee82effffffffca6,0x1fbfe82effffffffca5,0x1fbfe82fffffffffc85,2,0,0x1fdde826ffffffffcc6,0x1fdfe826ffffffffca6,
      0x1fffe826ffffffffca5,2,2,0x1fdde866ffffffffca6,2,0x1fdc6c26ffffffffcc7,0x1fdc6c66ffffffffca7,0x1fdc6de6ffffffffca5,2,2,2,0x1f9c6c3effffffffcc6,
      0,2,2,2,0x3f903822fffbffffd0a,0x3fb03822fffbffffd09,0x3fba3822fffbffffcc9,0x3fbeb82afffbffffcc6,2,0x3fbef82afffbffffca6,2,0x3fbeb82efffbffffca6,
      2,0x3fbbb822fffbffffcc7,2,0x3fbbf822fffbffffca7,0x3ffff822fffbffffca5,2,0x3ffff862fffbffffc85,2,0x3fd43c22fffbffffd07,0x3fd47c62fffbffffcc7,2,2,
      2,0x3fd43c66fffbffffcc7,2,2,2,0x3f903d32fffbffffd07,0x3f903d76fffbffffcc7,2,2,2,0x3f903d37fffbffffcc7,2,
      0x3f913d37fffbffffcc6,2,0xb812822fffbffffd8a,0xb912822ffffffffd4a,0xb952822ffffffffd49,0xf9d6826ffffffffcc9,0xfbde82effffffffcc6,2,2,0,0xfdde826ffffffffcc7,0xfdfe826ffffffffca7,
      0xfffe826ffffffffca6,0x2fffe826ffffffffc86,0x3fffe826ffffffffc85,0x3ffff826ffffffffc65,2,0xfdde866ffffffffca7,2,0x1fdd6c26ffffffffcc6,2,0x1fdd6c66ffffffffca6,2,2,
      0xf9d6c3effffffffcc6,0,2,2,2,0xb936823fffbffffd0a,0xbb3e823fffbffffd08,0xbbbe823fffbffffce8,0xbbfe82bfffbffffce6,2,0xbbfe82ffffbffffcc6,2,
      0x2bbbe823fffbffffcc8,0x2bbfe82bfffbffffcc6,2,0x2bbfe82ffffbffffca6,2,0x3bbbe823fffbffffcc7,2,0xbd7e823fffbffffd07,0xbdfe823fffbffffce7,2,2,0xfd7e863fffbffffcc7,
      2,2,2,0xb936933fffbffffd08,0xb937937fffbffffcc8,2,0x1b937d37fffbffffcc6,2,2,2,0xb802922ffebffffd8b,0xb803b63ffebffffd0b,
      2,0xbc03fe3ffebffffd08,0,0xfc03fe7ffebffffcc8,2,0x1fc43fe7ffebffffcc6,2,2,0xfc07fe3ffebffffcc8,0x1fc47fe3ffebffffcc6,2,2,
      2,0x1b803f73ffebffffd08,0x1f803f77ffebffffcc8,0x1f843f7fffebffffcc6,0x1f8c3f7fffebffffca6,2,2,0x1fc43f77ffebffffcc6,0x1fc47f77ffebffffca6,2,2,0x1b903f77ffebffffcc8,
      0x1b943f7fffebffffcc6,0x1b9c3f7fffebffffca6,2,2,2,2,0xb813b73ffebffffd09,0xb913b77ffebffffcc9,0xb953f7fffebffffcc6,0xb9d3f7fffebffffca6,2,0xf953f7fffebffffca6,
      2,2,2,2,0x1bc12922ffebffffd88,0x1fc16962ffebffffd28,2,2,2,0x3fd13922ffebffffd08,0x3ff13922ffebffffd07,0x3ffb3922ffebffffcc7,
      2,0x3ffbb922ffebffffcc6,0x3ffbf922ffebffffca6,0x3ffff922ffebffffca5,2,2,2,2,0x1bd36923ffebffffd08,2,2,2,
      0x1bd36933ffebffffd07,0x1bd37937ffebffffcc7,2,0x1bd37d37ffebffffcc6,2,0x1bc13b63ffebffffd08,2,2,2,0x1bc13b73ffebffffd07,0x1bd13b77ffebffffcc7,2,
      2,0x2b822a22efeafeffd8c,0x3bc32b22efeafeffd88,0x3fc36b62efeafeffd28,2,2,2,0x3fd33b22ffeafeffd08,2,2,2,0x3fd33b22fffafeffd07,
      0x3fd33b22fffffeffcc7,0x3fd73b22fffffeffcc6,2,0,0x3bd36b23efebfeffd08,2,2,0x3bd36b33efebfeffd07,0x3bd37b37efebfeffcc7,2,0x3bd37f37efebfeffcc6,2,
      0x3bd36b23effbfeffd07,0x3bd36b23fffffeffcc7,0x3bd76b23fffffeffcc6,2,0,0x3bc33b63efeaffffd08,2,2,0x3bc33b73efeaffffd07,0x3bd33b77efeaffffcc7,2,2,
      0,0x3ba22a22efeafeffd8a,0x3fb23a22ffeafeffd0a,0x3ff63e22ffeafeffd07,0x3ff67e62ffeafeffcc7,2,2,2,0x3ff63e66ffeafeffcc7,2,2,2,
      0x3fb23f32ffeafeffd07,0x3fb23f76ffeafeffcc7,2,2,2,0x3fb23f37ffeafeffcc7,2,0x3fb33f37ffeafeffcc6,2,0x3fb23a22fffafeffd09,0x3fb23a22fffffeffcc9,0x3fb63a22fffffeffcc8,
      2,0x3fb33a22fffffeffcc8,2,0x3bba2a22efeafeffd4a,2,0x3bbeaa2aefeafeffd47,0x3fbeea2eefeefeffcc7,2,2,2,0x3fbeea2eeffefeffcc6,2,
      0x3bbeea2aefeafeffd27,2,0x3bbeaa2eefeafeffd27,2,0x2ba3aa22efeafeffd89,0x2bb3ea23efebfeffd09,0x2bf7ea23efebfeffd07,2,0x2ff7ea63efebfeffcc7,2,2,2,
      0x2bb3eb33efebfeffd07,0x2bb3fb37efebfeffcc7,2,2,2,0x2bb3ea23effbfeffd08,0x2bb3ea23fffffeffcc8,0x2bb7ea23fffffeffcc7,2,0x3bb3ea23fffffeffcc7,2,0x2babea22efeafeffd49,
      0x2befea22efeafeffd47,0x2fffea26efeefeffcc7,2,2,2,0x2fffea26effefeffcc6,2,0x2fefea62efeafeffd07,2,2,0x2bafea2aefeafeffd47,0x2fbfea2eefeefeffcc7,
      2,2,2,0x2fbfea2eeffefeffcc6,2,0x2bafea2eefeafeffd27,2,0x2bbbaa22efeafeffd49,2,0x2bbfaa2aefeafeffd47,0x2fbfea2eefeefeffcc7,0x2fffea2eefeefeffcc6,
      0x2fffea6eefeefeffca6,2,2,2,0x2fbfea2eeffefeffcc6,2,0x2bbfaa2eefeafeffd27,2,0x2b822ba2efeafeffd8a,0x2b823be3efeaffffd0a,0x2bc23fe3efeaffffd08,0x2fc23fe7efeaffffcc8,
      2,0x3fc63fe7efeaffffcc6,2,2,0x2fc27fe3efeaffffcc8,0x3fc67fe3efeaffffcc6,2,2,2,0x3b823ff3efeaffffd07,0x3f823ff7efeaffffcc7,2,
      2,0x3b923ff7efeaffffcc7,2,2,2,0x2b833bf3efeaffffd08,0x2b933bf7efeaffffcc8,2,2,2,0,0x2b822be2efeafeffd6a,
      0x2bc22fe2efeafeffd68,0x2fc23fe6efeafeffd08,0x3fc23ff6efeafeffd06,0x3fd23ff7efeafeffcc6,0x3fd33ff7efeafeffcc5,0x3fd37ff7efebfeffc85,2,0x3fd37ff7effbfeffc84,2,2,0x3fd23ff6ffeafeffcc6,2,
      0x3fd23ff6fffafeffcc5,0x3fd23ff6fffffeffc85,0x3fd63ff6fffffeffc84,2,0x3fd33ff6fffffeffc84,2,2,0x3fc63fe6efeafeffd06,0x3fd63fe6ffeafeffcc6,2,0x3fd63fe6fffafeffcc5,0x3fd63fe6fffffeffc85,
      0,0x3fd73fe6fffffeffc84,2,2,0x2fc26fe2efeafeffd28,0x3fc66fe2efeafeffd26,0x3fd67fe2ffeafeffcc6,2,0x3fd67ff2ffeafeffcc5,0x3fd67ff7ffeafeffc85,0x3fd67fffffeafeffc84,0x3fde7fffffeafeffc64,
      2,0x3fd77ff7ffeafeffc84,0x3fd77ff7ffebfeffc64,0x3fd77ff7fffbfeffc63,2,0x3fd67fe2fffafeffcc5,0x3fd67fe2fffffeffc85,0,0x3fd77fe2fffffeffc84,0x3fd77fe3fffffeffc64,0x3fd77ff3fffffeffc63,0x3fd77ff7fffffeffc43,
      0x3fd77ffffffffeffc42,0x3fdf7ffffffffeffc22,2,0x3fde6fe6efeefeffca6,2,2,2,0x3fde6fe6effefeffca5,2,2,0xac0a8a2eeeafeffe0a,0xfc0e8e2eeeafeffd8a,
      2,2,0xfc5e8e2eeeafeffd88,0xfd7e8e3eeebfeffd08,0xff7e8e3eeebfeffd07,0x2fffe8e3eeebfeffcc7,0x2fffe8ebeeebfeffcc6,0x2fffe8efeeebfeffca6,2,0x3fffe8e3eeebfeffcc6,2,2,
      2,2,0xfdde8e6eeeefeffd08,2,2,2,0xfdde8e6eefefeffd07,0xfdde8e6fefffeffcc7,0xfdde8e6fffffeffcc6,0xfdde8e6ffffffffca6,0xfdde9e6ffffffffca5,2,
      2,0xfc0ede2eeeafeffd88,0xfc0ffe3eeeaffffd08,0,2,2,0xfc0ffe3efeaffffd07,0xfc0ffe3ffebffffcc7,2,2,0xfc0fde6eeeafeffd48,2,
      2,0x2bc2aaa2eeeafeffd8a,2,0x3be2aaa2eeeafeffd88,0x3ff2baa2feeafeffd08,2,2,2,2,0x3bfaaaa2eeeafeffd48,2,2,
      0x2be3aaa2eeeafeffd88,0x2bf3eaa3eeebfeffd08,0x2bf7eaa3eeebfeffd07,2,2,2,2,0x2bfbaaa2eeeafeffd48,2,2,0x2bc2aba2eeeafeffd89,0x2bc2bbe3eeeaffffd09,
      0x2bc2bfe3eeeaffffd08,0x2fc2bfe7eeeaffffcc8,2,0x3fc6bfe7eeeaffffcc6,2,2,2,0x2bc3bbf3eeeaffffd07,0x2bd3bbf7eeeaffffcc7,2,2,2,
      0x2bc2bbe3efeaffffd08,0x2bc2bbe3ffebffffcc8,0x3bc2bbe3fffbffffcc6,2,2,0x2bc3bbe3fffbffffcc6,2,2,0xacae8a2eeeafeffdaa,0xacfe8a2eeeafeffda8,0xbdfe8a3eeebfeffd28,2,
      2,2,2,0xedfe8a6eeeefeffd28,2,2,2,0xedfe8a6eefefeffd27,0xedfe8a6fefffeffce7,0xedfe8a6fffffeffce6,0xfdfe8a6ffffffffca6,0xfdfe9a6ffffffffca5,
      2,2,2,0xaebe8a2eeeafeffda8,0xbfbe8a3eeebfeffd28,2,2,2,2,0x2afbe8a2eeeafeffd68,2,0x3afbe8a2eeeafeffd67,
      0x3ffbf8a2feeafeffce7,2,2,2,2,2,0xac0aae2eeeafeffdca,0xac0afe2eeeafeffdc8,0xbc0bfe3eeeaffffd48,2,2,2,
      0xbc0bfe3efeaffffd47,0xbc0bfe3ffebffffd07,2,2,0xec0bfe6eeeafeffd68,2,2,2,0xac0abe2eeeafeffdc9,0xbc0bbe3eeeaffffd49,2,0xbc1bbf3eeeaffffd47,
      0xbd1bbf7eeeaffffd07,2,2,0xbd3fbf3eeebffffcc7,0xbf3fbf3eeebffffcc6,2,0xbd7fbf3eeebffffcc6,2,2,2,2,0xbc0bbe3efeaffffd48,
      0xbc0bbe3ffebffffd08,0x1bc0bbe3fffbffffd06,0x1bd0bbe3ffffffffcc6,0x1bd4bbe3ffffffffcc5,2,2,0x3fd0bbe3fffbffffca6,0x3ff0bbe3fffbffffca5,2,2,2,0xbc1bbe3fffbffffd06,
      0xbd1bbe3ffffffffcc6,0xbd5bbe3ffffffffcc5,2,2,0xbd3fbe3fffbffffca6,0xbf3fbe3fffbffffca5,2,0xbd7fbe3fffbffffca5,2,2
    ] = some [] := by decide +kernel

private theorem chunk_28 :
    checkFlat 20 21 true 0x2000a08bb2abfbff 19 14 5 [
      0x8082822ecaefeffe2e,0x80c2822ecbefeffe2c,0x81c2822fcbffeffdcc,0x81d2822fdbffeffdca,0x91d2822ffffffffd4a,0xb1d2822ffffffffd49,0x2b9f2a22ffffffffcc9,0x2bdfaaa2ffffffffcc6,2,2,0x2bdfaae2ffffffffca6,2,
      0x3bbf2a22ffffffffcc7,2,0,0x2bbfaa22ffffffffcc7,0x2bbfea22ffffffffca7,0x2bffea22ffffffffca6,2,0,0x2b9f2ba2ffffffffcc7,2,0x2b9f2be2ffffffffca7,0x2bdf2fe2ffffffffca5,
      2,2,0x95d2822ffffffffd49,0xddd6862ffffffffcc9,0xfdde8e2ffffffffcc6,2,0xfdfe8e2ffffffffca6,0xfffe8e2ffffffffca5,0x2fffe8e2ffffffffc85,0x3fffe8e2ffffffffc84,0x3ffff8e2ffffffffc64,2,
      0xfddeae2ffffffffca6,0xfddebe2ffffffffca5,2,0x1ddd6c62ffffffffcc7,2,2,0xddde862ffffffffcc8,0xddfe862ffffffffca8,0xfffe862ffffffffca6,0x2fffe862ffffffffc86,0x3fffe862ffffffffc85,0x3ffff862ffffffffc65,
      2,2,0xddd6de2ffffffffcc6,0xddd6fe2ffffffffca6,0xfdd6fe2ffffffffca5,2,2,2,0x91d2922ffffffffd49,0x91d3b63ffffffffcc9,0xb1d3be3ffffffffcc7,0xb9d3be3ffffffffca7,
      0xbddbbe3ffffffffca5,2,2,2,0x95d3fe3ffffffffcc6,0x9dd3fe3ffffffffca6,2,2,2,0x191d3f73ffffffffcc6,2,0x191d3f77ffffffffca6,
      2,2,0x91d3b73ffffffffcc8,0x91d3b77ffffffffca8,0x91d3f7fffffffffca6,0,0xd1d3f7fffffffffc86,0x1d5d3f7fffffffffc84,0x3d5d3f7fffffffffc64,2,2,2,
      0x91f6823fdbffeffd4a,0xb3fe823fdbffeffd47,0xbbfe823fdbffeffd27,2,0x2b3fe823fdbffeffd27,0x3b3fe823fdbffeffd26,0x3f3ff823fdbffeffce6,2,2,0x2bbfea23ffbffeffcc7,2,0x3bbfea23ffbffeffcc6,
      2,2,0,0x95fe823fdbffeffd48,0x9dfe823fdbffeffd28,0xbdfe8a3fdbffeffd26,0x2bdfeaa3ffbffeffcc6,2,0x2bdfeba3ffbffeffcc5,2,0,0xbdfeae3fdbffeffce6,
      2,0xbdfebe3fdbffeffce5,0xbdffbe3fdbfffffca5,2,0,0xddfe863fdfffeffcc8,0xfdfe8e3fdfffeffcc6,2,0xfdfeae3fdfffeffca6,0xfdfebe3fdfffeffca5,2,0x1ddfec63fdfffeffcc6,
      2,2,2,0,2,0x91f6933fdbffeffd48,0x91f7937fdbffeffd08,0x91f7d3ffdbffeffd06,0,0xd1f7d7ffdbffeffcc6,2,2,
      0x191f7d37fdbffeffd06,0x1d1f7d77fdbffeffcc6,2,0x1d5f7d77fdbffeffcc5,0x1ddf7d77fdfffeffc85,2,0,0x3d1f7d37fdbffeffcc6,2,0x3d5f7d37fdbffeffcc5,2,0x91f7b73fdbfffffcc8,
      0xb1f7bf3fdbfffffcc6,0xb9f7bf3fdbfffffca6,2,2,2,0x191f7f73fdbfffffcc6,2,2,0,0x181c2822fdbffeffdca,0x191c2822ffffffffd4a,0x1b1c2822ffffffffd49,
      0x3b9e2a22ffffffffcc9,0x3bdeaaa2ffffffffcc6,2,0x3bdeeaa2ffffffffca6,0x3bdfeaa2ffffffffca5,0x3bdfeaa3ffffffffc85,2,0x3bdeaae2ffffffffca6,2,2,0x3bbfaa22ffffffffcc6,2,
      0x3bbfea22ffffffffca6,0x3bffea22ffffffffca5,2,0,0x3b9e2ba2ffffffffcc7,2,0x3b9e2be2ffffffffca7,0x3bde2fe2ffffffffca5,2,2,0x195c2822ffffffffd49,0x1ddc6862ffffffffcc9,
      0x1fdce8e2ffffffffcc6,2,0x1fdee8e2ffffffffca6,2,0x1fdceae2ffffffffca6,0x1fdcebe2ffffffffca5,2,0x1ddc6c62ffffffffcc8,2,0x1ddde862ffffffffcc7,0x1ddfe862ffffffffca7,0x1fffe862ffffffffca5,
      2,2,2,0x1ddc6de2ffffffffcc6,0x1ddc6fe2ffffffffca6,0x1fdc6fe2ffffffffca5,2,2,2,0x191c2922ffffffffd49,0x191c3b63ffffffffcc9,0x1b1c3be3ffffffffcc7,
      0x1b9c3be3ffffffffca7,0x1bdcbbe3ffffffffca5,2,2,2,0x195c3fe3ffffffffcc6,0x19dc3fe3ffffffffca6,2,2,2,0x191c3f73ffffffffcc7,2,
      0x191c3f77ffffffffca7,2,0x191d3b73ffffffffcc7,0x191d3b77ffffffffca7,0x191d3f7fffffffffca5,0,0x1d1d3f7fffffffffc85,0x1d5d3f7fffffffffc84,2,2,2,0x3d1c3822fdbffeffd4a,
      0x3f3c3822fdbffeffd48,0x3fbe3a22ffbffeffcc8,2,0x3fbfba22ffbffeffcc6,2,0x3fbffa22ffbffeffca6,0x3ffffa22ffbffeffca5,2,0x3fbe3ba2ffbffeffcc6,2,0x3fbe3be2ffbffeffca6,2,
      0,0x3f3e3822fdbffeffd28,0x3f3fb822fdbffeffd26,0x3f3ff823fdbffeffce6,0x3f7ff823fdbffeffce5,0x3ffff863fdfffeffc85,0x3ffff8e3fdfffeffc84,0x3ffffae3fdfffeffc64,0x3ffffbe3fdfffeffc63,2,2,0,
      2,0x3fbff822fdbffeffce6,0x3ffff822fdbffeffce5,0x3ffff862fdfffeffca5,2,0,2,0x3d5c3c22fdbffeffd48,0x3ddc7c62fdfffeffcc8,2,0x3dddfc62fdfffeffcc6,0x3ddffc62fdfffeffca6,
      2,2,0x3ddc7de2fdfffeffcc6,0x3ddc7fe2fdfffeffca6,0x3fdc7fe2fdfffeffca5,2,2,0,0x3d5c3c66fdbffeffd08,0x3d5c3de6fdbffeffd06,0x3ddc3fe6fdbffeffcc6,0x3fdc3fe6fdbffeffcc5,
      0x3fde3fe6ffbffeffc85,2,0,2,0x3d5c3fe7fdbfffffca6,0x3f5c3fe7fdbfffffca5,2,2,0,0x3d5c3c7efdbffeffd06,0,0x3d5c3c7ffdbffeffce6,
      2,2,0x3d1c3d32fdbffeffd47,0x3d1c3d76fdbffeffd07,2,2,0x3d1c3f73fdbfffffcc7,2,2,0x3d1d3f73fdbfffffcc6,2,0,
      0x3d1c3d37fdbffeffd07,2,0x3d1d3d37fdbffeffd06,0x3d1f7d37fdbffeffcc6,2,2,0x183d2832fcbffeffdc8,0x383f2832fcbffeffd88,2,0x3a3f2832fcbffeffd87,0x3bbf2a32febffeffd07,2,
      2,2,0x3bbf2a32ffbffeffd06,0x3bbf2a32ffffffffcc6,0x3bff2a32ffffffffcc5,2,0x3bbf2b32ffffffffcc5,2,0x193f6833fcbffeffd48,2,2,2,
      0x193f6933fcbffeffd47,0x193f7b73fcbfffffcc7,2,2,0x193f7f73fcbfffffcc6,2,0x193f7b73fdbfffffcc6,2,0x3d3d3832fcbffeffd48,0x3f3d3832fcbffeffd47,0x3fbf3a32febffeffcc7,2,
      0x3fbfba32febffeffcc6,0x3fbffa32febffeffca6,0x3ffffa32febffeffca5,2,2,0x3fbf3a32ffbffeffcc6,2,2,2,2,0x183d3837fcbffeffd68,2,
      0x183d3937fcbffeffd67,0x193d3b77fcbfffffce7,2,2,2,0x193d3b77fdbfffffce6,0x193d3b77ffffffffca6,0x1b3d3b77ffffffffca5,2,0x197d3b77ffffffffca5,2,2,
      0xc1c6826ecbefeffdac,0x1c3d6836ecbefeffda8,0x3c3f6836ecbefeffd68,2,0x3e3f6836ecbefeffd67,0x3fbf6a36eebefeffce7,2,2,2,0x3fbf6a36efbefeffce6,2,0x1d3f6837ecbffeffd28,
      2,2,0x1d3f6937ecbffeffd27,2,0x1d3f6837edbffeffd27,2,0x3d3d7836fcbefeffd28,0x3f3d7836fcbefeffd27,2,2,2,0x3d3d7836fdbefeffd27,
      2,0x1c3d7837ecbefeffd68,0x1c3d7937ecbefeffd67,0x1d3d7b77ecbeffffce7,2,2,2,0x1d3d7b77edbeffffce6,2,2,0xc5de826ecbefeffda9,0xcdfe826ecbefeffd69,
      0xeffe826ecbefeffd67,0x2effe826ecbefeffd47,0x3effe826ecbefeffd46,0x3ffff826fcbefeffce6,2,2,0x3ffff826fdbefeffce5,2,0x2fffea26eebefeffce7,2,0x3fffea26eebefeffce6,0x3ffffa26febefeffca6,
      2,0x3ffffa26ffbefeffca5,2,2,0x2fffea26efbefeffce6,2,0xedfe8a6ecbefeffd67,0x2fdfeaa6eebefeffce7,2,2,0x2fdfeba6eebefeffce6,2,
      0x2fdfeaa6efbefeffce6,2,0xedfeae6ecbefeffd27,2,0xedfebe6ecbefeffd26,0xfdffbe7ecbeffffca6,2,2,2,0xfdffbe7edbeffffca5,2,0xd5fe827ecbffeffd29,
      0xf7fe827ecbffeffd27,0x2f7fe827ecbffeffd07,0x3f7fe827ecbffeffd06,0x3f7ff827fcbffeffcc6,2,0x3f7ff827fdbffeffcc5,2,2,2,0xd5fe937ecbffeffd27,0xd5ff937ecbffeffd07,2,
      2,0xd5fe827edbffeffd28,2,0xddde866ecfefeffd29,0xfdde8e6ecfefeffd27,2,0xfddeae6ecfefeffd07,0xfddebe6ecfefeffd06,0xfddfbe7ecfeffffca6,2,2,0xfddfbe7edfeffffca5,
      2,2,2,0xddde866edfefeffd28,2,0x1c5c6c26ecbefeffda9,0x3d5c7c26fcbefeffd29,0x3f7c7c26fcbefeffd27,2,0x3f7e7c26fcbefeffd07,2,2,
      0x3d5c7d36fcbefeffd27,2,0x3d5c7d37fcbefeffd07,0x3d5d7d37fcbefeffd06,0x3d5f7d37fcbffeffcc6,2,0x3d5f7d37fdbffeffcc5,2,0x3d5c7c26fdbefeffd28,2,0x1ddc6c66ecfefeffd29,2,
      2,0x1ddc6de6ecfefeffd27,0x1ddc6fe6ecfefeffd07,0x1fdc6fe6ecfefeffd06,0x3fde6fe6eefefeffca6,2,2,0x3fde6fe6effefeffca5,2,2,0x1ddc6c66edfefeffd28,2,
      0x1c5c7c66ecbefeffd69,0x1c5c7d76ecbefeffd67,0x1d5c7f77ecbeffffce7,2,0x1d5d7f77ecbeffffce6,0x1d5f7f77ecbfffffca6,2,0x1d5f7f77edbfffffca5,2,2,0x1d5c7f77edbeffffce6,2,
      0x1c5c7d77ecbefeffd47,0x1c5d7d77ecbefeffd46,0x1d5f7d77ecbffeffce6,2,2,0x1d5f7d77edbffeffce5,2,0x1c5c7de6ecbefeffd67,0x1cdc7fe6ecbefeffd27,0x1edc7fe6ecbefeffd26,0x3fde7fe6eebefeffca6,2,
      2,2,0x3fde7fe6efbefeffca5,2,2,0x1d5c7fe7ecbeffffce7,0x1f5c7fe7ecbeffffce6,2,2,2,0x1d5c7fe7edbeffffce6,2,
      0xc1c6c3eecbefeffda9,0,0xc1c7c3fecbefeffd69,0xc1d7d3fecbefeffd67,0xd1d7f7fecbeffffce7,2,2,2,0xd1d7f7fedbeffffce6,2,0xd1f7d3fecbffeffd07,2,
      2,0xd1f7d3fedbffeffd06,2,0x1c1c7d3fecbefeffd67,0x1d1c7f7fecbeffffce7,2,2,2,0x1d1c7f7fedbeffffce6,2,0x3d1c7d3ffcbefeffd07,2,
      2,0x3d1c7d3ffdbefeffd06,2,0xc1c7c7eecbefeffd69,0x1c1c7d7eecbefeffd67,0x1d1c7f7fecbeffffce7,2,0x1d1d7f7fecbeffffce6,0x1d1f7f7fecbfffffca6,2,0x1d1f7f7fedbfffffca5,2,
      2,0x1d1c7f7fedbeffffce6,2,0x3d1c7d7efcbefeffd07,2,2,0x3d1c7d7efdbefeffd06,2,2,0x82ca82aecaefeffe2a,0xc3ce82eecaefeffdaa,2,
      0xc7de82eecaefeffda8,0xd7fe82fecaffeffd28,0xf7fe82fecaffeffd27,2,2,2,2,0xdfde86eeceefeffd28,2,2,2,0xdfde86eedeefeffd27,
      2,2,0xc3cec3eecaefeffda8,0xc3cfc3fecaefeffd68,2,2,0xc3cfc7eecaefeffd68,2,2,0x283ea82aecaefeffdca,2,0x2a3fa82aecaefeffdc8,
      0x2b3fe82becaffeffd48,0x2b7fe82becaffeffd47,0x2fffe86beceffeffcc7,0x2fffe8ebeceffeffcc6,0x2fffeaebeceffeffca6,0x2fffebebeceffeffca5,2,2,2,0x2fffe86bedeffeffcc6,2,2,
      2,2,0x2bbfaa2aeeaefeffd48,2,2,2,0x2bbfaa2aefaefeffd47,0x2bbfaa2affefffffcc7,0x2bffaa2affefffffcc6,2,2,2,
      0x2bbfab2affefffffcc6,2,0x3a3ea82aecaefeffdc8,0x3f3eb82afcaefeffd48,2,2,2,2,0x3bbeaa2aeeaefeffd48,2,2,2,
      0x3bbeaa2aefaefeffd47,0x3bbeaa2affefffffcc7,0x3bfeaa2affefffffcc6,2,2,2,0x3bbeab2affefffffcc6,2,0x8aee82aecaefeffdca,0x8efe82aecaefeffdc8,0x9ffe82becaffeffd48,2,
      2,2,2,0xdefe86aeceefeffd48,2,2,2,0xdefe86aedeefeffd47,0xdefe86affefffffcc7,0xfefe86affefffffcc6,2,2,
      0xdefe86affffffffcc6,0xdffe86affffffffca6,2,0xdefe96affefffffcc6,2,0xaafe82aecaefeffdc8,0xbbfe82becaffeffd48,2,2,2,2,0x2bafea2aeeaefeffd48,
      2,0x3bafea2aeeaefeffd47,0x3fbffa2afeaefeffcc7,2,2,2,2,2,0x2bafea2aefaefeffd47,0x2bafea2affefffffcc7,0x2befea2affefffffcc6,2,
      2,0x2bafea2affffffffcc6,0x2bbfea2affffffffca6,2,0x2bafeb2affefffffcc6,2,2,0x82ca82eecaefeffe0a,0x82cac3eecaefeffe08,0x83cbc3fecaefeffda8,2,2,
      2,0xc2cbc7eecaefeffda8,2,2,2
    ] = some [] := by decide +kernel

private theorem chunk_29 :
    checkFlat 20 61 true 0x2000a08bb2abfbff 19 14 6 [
      0x2c882822ecaafeffdee,0x3ccc2c22ecaafeffdea,0x3ddc3c22fcaafeffd6a,2,2,0x3ddc3d32fcaafeffd68,0x3ddc3f73fcaaffffce8,2,2,0x3ddd3f73fcaaffffce7,2,0x3ddc3f73fdaaffffce7,
      2,0x3ddc3d37fcaafeffd28,2,0x3ddd3d37fcaafeffd27,0x3ddf7d37fcabfeffcc7,2,2,2,0x3ddc3c22fdbafeffd68,0x3ddc3c22fffbffffce8,0x3fdc3c22fffbffffce7,2,
      0,0x3ddd3c22fffbffffce7,2,0x3ddc3d22fffbffffce7,2,0x3ddc3c22fdbffeffd28,0,0x3ddd3c22fdbffeffd27,0x3ddf7c23fdbffeffcc7,2,2,2,
      0x3dcc6c62eceafeffd6a,2,0x3dcdec62eceafeffd68,0x3dcfec62eceafeffd48,2,0x3ddfec63ecebfeffce8,2,2,2,2,0x3dcc6de2eceafeffd68,0x3dcc6fe2eceafeffd48,
      0x3fcc6fe2eceafeffd47,0x3fce6fe2eeeafeffd07,2,0x3fce6fe2efeafeffd06,0x3fce6fe2ffebffffca6,0x3fce6fe2fffbffffca5,2,2,0,0x3dcc7fe3eceaffffce8,0x3fcc7fe3eceaffffce7,2,
      0x3dcc7ff3eceaffffce7,2,2,0x3dcc7fe3edeaffffce7,2,0x3dcc6c62edeafeffd69,0x3dcc6c62ffebffffce9,0x3fcc6c62ffebffffce8,2,0x3dcc6c62fffbffffce8,2,0x3dcd6c62fffbffffce7,
      2,2,0x3dcc6d62ffebffffce8,2,0x3cdc6c26ecaefeffd6a,2,0x3cddec26ecaefeffd68,0x3cdfec26ecaefeffd48,2,0x3ddfec27ecaffeffce8,2,2,
      2,2,0x3cdc6c3eecaefeffd68,0,0x3cdc7c3fecaefeffd28,2,0x3cdc7d3fecaefeffd27,2,0x3cdc6c26ecbefeffd69,0x3cdc6c26fcbffeffd29,0x3cdd6c26fdbffeffd27,2,
      0x3ddf6c27fdbffeffcc7,2,2,2,0x3cdc6c26fdbffeffd28,2,0x3ccc3c66ecaafeffd8a,0x3ccc3d76ecaafeffd88,0x3dcc3f77ecaaffffd08,2,0x3dcd3f77ecaaffffd07,2,
      2,0x3dcc3f77edaaffffd07,2,0x3cdc3d77ecaafeffd48,0x3cdd3d77ecaafeffd47,0x3ddf7d77ecabfeffcc7,2,2,2,2,2,0x3ccc3de6ecaafeffd88,
      0x3ccc3fe6ecaafeffd68,0x3ecc3fe6ecaafeffd67,0x3fce3fe6eeaafeffd07,2,2,0x3fce3fe6efaafeffd06,2,0x3dcc3fe7ecaaffffd08,0x3fcc3fe7ecaaffffd07,0x3fce3fe7eeaaffffcc7,2,0x3fce3fe7efaaffffcc6,
      2,2,2,0x3dcc3fe7edaaffffd07,2,0x3ccc3c7eecaafeffd88,0,0x3cdc3c7fecaafeffd48,2,2,0x3ea82822ecaafeffdeb,0x3fb83822fcaafeffd6b,
      2,2,0x3fb83d32fcaafeffd68,0x3fb83d76fcaafeffd28,2,2,0x3fb83f73fcaaffffce8,2,2,0x3fb93f73fcaaffffce7,2,0x3fb83f73fdaaffffce7,
      2,0x3fb83d37fcaafeffd28,2,0x3fb93d37fcaafeffd27,0x3fbb7d37fcabfeffcc7,2,2,2,0x3fb83822fdbafeffd69,0x3fb83822fffbffffce9,0,0x3ff83822fffbffffce8,
      2,0x3fb93822fffbffffce8,2,0x3fb83922fffbffffce8,2,0x3fb83822fdbffeffd29,0x3fbc3822fdbffeffd28,0x3fbc7826fdbffeffce8,2,2,0x3fb93822fdbffeffd28,0x3fbb7823fdbffeffcc8,
      2,2,0x3fbb7933fdbffeffcc6,0x3fbb7937fdbffeffca6,2,2,0x3faa2a22eeaafeffd6b,2,0x3fabaa22eeaafeffd69,0x3fbbea23eeabfeffce9,0x3fffea23eeabfeffce7,2,
      2,2,0x3fbbeb33eeabfeffce7,2,2,0x3fbbea23efbbfeffce7,2,2,0x3fabea22eeaafeffd49,0x3fefea22eeaafeffd47,0x3fffea26eeaefeffce7,2,
      2,0x3fffea26eebefeffce6,0x3fffea26febffeffca6,0x3fffea26ffbffeffca5,2,0x3fffea26ffbffeffca5,2,0x3fefea62eeeafeffd07,2,0x3fefea62efeafeffd06,0x3fefea62ffebffffca6,0x3fefea62fffbffffca5,
      2,0x3fefea62fffbffffca5,2,0x3fefeb62ffebffffca5,2,0x3faa2ba2eeaafeffd69,0x3faa3be3eeaaffffce9,0x3fea3fe3eeaaffffce7,0x3fea3fe7eeaaffffcc7,2,2,0x3faa3ff3eeaaffffce7,
      0x3faa3ff7eeaaffffcc7,2,2,0x3fab3bf3eeaaffffce7,2,2,0x3faa3be3efaaffffce8,2,0x3faa2be2eeaafeffd49,0x3fea2fe2eeaafeffd47,0x3fea3fe6eeaafeffd07,0x3fea3ff6eeaafeffd06,
      0x3ffa3ff7eeaafeffcc6,0x3ffb3ff7eeaafeffcc5,0x3ffb7ff7eeabfeffc85,2,2,2,2,0x3fea6fe2eeeafeffd07,2,0x3fea6fe2efeafeffd06,0x3fea6fe2ffebffffca6,0x3fea6fe2fffbffffca5,
      2,2,0,0x3faa2a22efaafeffd6a,0x3faa2a22ffebffffcea,0x3fea2a22ffebffffce9,2,0x3faa2a22fffbffffce9,2,0x3fab2a22fffbffffce8,2,2,
      0x3faa2b22ffebffffce9,2,0x3eba2822ecaafeffdab,2,0x3ebba822ecaafeffda9,0x3fbbe823ecabfeffd29,0x3fffe823ecabfeffd27,0x3fffe827ecaffeffce7,2,0x3fffe827ecbffeffce6,0x3fffe827fcbffeffcc6,0x3fffe827fdbffeffcc5,
      2,0x3fffe863ecebfeffce7,2,0x3fffe863edebfeffce6,2,2,0x3fbbe933ecabfeffd27,0x3fbbf937ecabfeffce7,2,0x3fbbfd37ecabfeffce6,0x3fbbfd77ecabfeffcc6,2,
      2,0x3fbbe823edbbfeffd27,0x3fbbe823fdbffeffce7,0x3fbfe823fdbffeffce6,0x3fbfe827fdbffeffcc6,2,0,2,0x3ebbe822ecaafeffd89,0x3effe822ecaafeffd87,0x3effe826ecaefeffd47,2,
      0x3effe826ecbefeffd46,0x3effe826fcbffeffd06,0x3effe826fdbffeffd05,0x3fffe826ffffffffc85,0,0,0x3fffe926ffffffffc84,2,0x3fffe926ffffffffc84,2,0x3effe826fdbffeffd05,0x3fffe826ffffffffc85,
      0,0,0x3fffe926ffffffffc84,2,0x3fffe926ffffffffc84,2,0x3fffe862eceafeffd27,2,2,0x3fffe862edeafeffd26,0x3fffe862ffebffffca6,0,
      0x3fffe862fffbffffca5,2,0x3fffe862fffbffffca5,2,0x3fffe962ffebffffca5,2,0x2ec8a8a2ecaafeffdea,0x2fc8e8e2eceafeffd6a,2,0x2fcde8e2eceafeffd68,0x2fdfe8e3ecebfeffce8,2,
      2,2,2,0x2fdde8e6eceefeffd08,2,2,0x2fdde8e6ecfefeffd07,0x2fdde8e6fcfffeffcc7,0x2fdde8e6fdfffeffcc6,2,2,0x2fc8ede2eceafeffd68,
      0x2fc8ffe3eceaffffce8,0,2,2,0x2fc8ffe3edeaffffce7,2,0x2fc8fde6eceafeffd28,2,2,0x2fc8e8e2edeafeffd69,0x2fc8e8e2ffebffffce9,0,
      0x3fc8e8e2fffbffffce7,2,2,0x2fc9e8e2fffbffffce7,2,2,0x2fc8e9e2ffebffffce8,2,0x2fcaaaa2eeaafeffd6a,2,0x2febaaa2eeaafeffd68,0x2ffbeaa3eeabfeffce8,
      0x2fffeaa3eeabfeffce7,2,2,2,2,0x2ffbaaa2eeaafeffd48,2,0x2fcaaba2eeaafeffd69,0x2fcabbe3eeaaffffce9,0x2fcabfe3eeaaffffce8,0x2fcabfe7eeaaffffcc8,2,
      2,0x2fcbbbf3eeaaffffce7,2,2,0x2fcabbe3efaaffffce8,2,0x2fcaaaa2efaafeffd69,0x2fcaaaa2ffebffffce9,0,0x3fcaaaa2fffbffffce7,2,2,
      0x2fcbaaa2fffbffffce7,2,2,0x2fcaaba2ffebffffce8,2,0x2ecae8a2ecaafeffdaa,0x2ecfe8a2ecaafeffda8,0x2fdfe8a3ecabfeffd28,2,2,2,2,
      0x2edfe8a6ecaefeffd48,2,2,0x2edfe8a6ecbefeffd47,0x2edfe8a6fcbffeffd07,0x2edfe8a6fdbffeffd06,2,2,0x2eebe8a2ecaafeffda8,0x2ffbe8a3ecabfeffd28,2,2,
      2,2,0x2efbe8a2ecaafeffd88,2,0x2ec8aae2ecaafeffdaa,0x2ec8afe2ecaafeffda8,0x2fc8bfe3ecaaffffd28,2,2,2,0x2fc8bfe3edaaffffd27,2,
      0x2ec8bfe6ecaafeffd68,2,2,0x2ec8abe2ecaafeffda9,0x2fc8bbe3ecaaffffd29,2,0x2fc9bbf3ecaaffffd27,0x2fd9bbf7ecaaffffce7,2,2,2,2,
      0x2fc8bbe3edaaffffd28,2,0x2caca82aecaafeffdea,0x2cbce82eecaefeffd6a,2,0x2cfde82eecaefeffd68,0x2dffe82fecaffeffce8,0x2fffe82fecaffeffce7,2,2,2,2,
      0x2dfde86eeceefeffd08,2,2,0x2dfde86eedeefeffd07,2,0x2cbcec3eecaefeffd68,0x2cbcfc3fecaefeffd28,2,2,0x2cbcfc7eecaefeffd28,2,2,
      0x2cbce82eecbefeffd69,0x2cbce82efcbffeffd29,0x2cbde82efdbffeffd27,2,0x2dbfe82ffdbffeffcc7,0x2fbfe82ffdbffeffcc6,2,2,2,0x3cbce82efdbffeffd27,2,0x3dbcf82efdbffeffce7,
      2,2,0x2cbea82aecaafeffdaa,2,0x2ebfa82aecaafeffda8,0x2fbfe82becabfeffd28,0x2fffe82becabfeffd27,0x2fffe86becebfeffce7,2,0x2fffe86bedebfeffce6,2,2,
      2,2,0x2fbfaa2aeeaafeffd48,2,2,0x2fbfaa2aefaafeffd47,0x2fbfaa2affebffffcc7,0x2fffaa2affebffffcc6,2,2,0x2fbfaa2afffbffffcc6,2,
      0x2fbfab2affebffffcc6,2,0x2caee82aecaafeffdaa,0x2cefe82aecaafeffda8,0x2dffe82becabfeffd28,2,2,2,2,0x2defe86aeceafeffd48,2,2,
      0x2defe86aedeafeffd47,0x2defe86affebffffcc7,0x2fefe86affebffffcc6,0x2fefea6affebffffca6,2,2,0x2defe86afffbffffcc6,2,0x2defe96affebffffcc6,2,0x2eafe82aecaafeffda8,0x2fbfe82becabfeffd28,
      2,2,2,2,0x2fafea2aeeaafeffd48,2,2,0x2fafea2aefaafeffd47,0x2fafea2affebffffcc7,0x2fefea2affebffffcc6,0x2fefea6affebffffca6,2,
      2,0x2fafea2afffbffffcc6,2,0x2fafeb2affebffffcc6,2,0x2caca82eecaafeffdca,0x2cacac3eecaafeffdc8,0x2cbcbc3fecaafeffd68,2,2,2,0x2cacbc7eecaafeffd88,
      2,2
    ] = some [] := by decide +kernel

private theorem chunk_30 :
    checkFlat 21 30 false 0x8000808be88bebff 18 18 5 [
      0x30002022ff32faffe4e,0x34002022ff76feffdce,0x34402022fff6feffdcc,0x34c02022fff6feffdac,0x3ec0a0a2fff6feffda8,0x3fc2a2a2fff6feffd48,2,2,0x3fc2a3a2fff6feffd47,0x3fc2b3e3fff6ffffcc7,0x3fc2b7e3fff6ffffcc6,2,
      2,2,0,0x3ec8a8a2fff6feffd68,2,2,0x3ecae0a2fff6feffd48,2,2,2,0x3ec0aae2fff6feffd48,2,
      0x3ec0abe2fff6feffd47,0x3fc0bbe3fff6ffffcc7,2,2,0x3fc1bbe3fff6ffffcc6,2,0,2,0x35c06062fff6feffd4c,0x3fc0e0e2fff6feffd48,0x3fc2e2e2fff6feffd08,2,
      0x3fc2e3e2fff6feffd07,2,0x3fc8e8e2fff6feffd08,2,2,0x3fcae0e2fff6feffd08,2,2,0x3fc0eae2fff6feffd08,0x3fc0ebe2fff6feffd07,2,2,
      0x37c16162fff6feffd49,0x37c36362fff6feffd09,0x37e3e362fff6feffd07,0x37ebe362fff6feffce7,2,0x37fbe362fff6feffcc7,2,2,0x37c363e2fff6feffd08,0x37c36be2fff6feffce8,2,2,
      2,0x35c5e062fff6feffd49,0x35cfe062fff6feffd09,0x37efe062fff6feffd07,0x37ffe062fff6feffce7,0x37ffe072fff6feffce6,2,0x37efe262fff6feffce7,2,2,2,0x35dde066fff6feffce9,
      2,0x35fde076fff6feffce7,0x35ffe076fff6feffcc7,0x37ffe076fff6feffcc6,0x37ffe276fff6feffca6,2,2,2,0x35c065e2fff6feffd49,0x35c06fe2fff6feffd09,0x37c06fe2fff6feffd08,0x37c26fe2fff6feffce8,
      2,0x3dc06feafff6feffd07,0x3dc86feefff6feffcc7,2,2,0x3dc86feafff6feffce7,2,2,0x35c07de6fff6feffce9,0x3dc07deefff6feffce7,0x3dc87deefff6feffcc7,2,
      0x3dc87deefff6feffcc7,2,0x35c07df6fff6feffce8,2,2,0x34042022ff7efeffdcc,0x340c2022ff7efeffdac,0x3c2ca02aff7efeffda8,0x3c3ea02aff7efeffd68,2,2,0x3caee02aff7efeffd48,
      2,2,2,0x3caca82aff7efeffd68,2,2,0x3c2ca82eff7efeffd68,2,2,0x341c6026ff7efeffd4c,0x3c3ce02eff7efeffd48,0x3c3ee02eff7efeffd28,
      2,0x3cbee02eff7efeffd08,2,2,0x3cbce82eff7efeffd08,2,2,0x3c3ce82eff7efeffd28,2,0x343d6036ff7efeffd49,0x343f6036ff7efeffd29,0x363fe036ff7efeffd27,
      0x36bfe036ff7efeffd07,2,0x37bfe236ff7efeffcc7,2,2,2,2,0x343d7037ff7efeffd09,0x343d7137ff7efeffd08,2,0x343d7537ff7efeffd07,0x343d7d77ff7efeffcc7,
      2,2,2,0x345de026ff7efeffd49,0x34dfe026ff7efeffd09,0x36ffe026ff7efeffd07,0,0x37ffe226ff7efeffcc7,0x37ffe326ff7efeffcc6,2,2,2,
      2,0x35dde066ff7efeffce9,2,0x37dde166ff7efeffce7,2,2,2,0x341c643eff7efeffd49,0x341c6c3eff7efeffd29,0x3c1c6cbeff7efeffd27,0x3c9c6efeff7efeffcc7,2,
      2,2,0x3c9c6cbeff7efeffd07,2,0x341c743fff7efeffd09,0x341d753fff7efeffd07,2,2,0x341c753fff7efeffd08,2,0x341c7c7eff7efeffce9,0x3c1c7cfeff7efeffce7,
      2,0x3c9c7cfeff7efeffcc7,2,0x341c7d7eff7efeffce8,2,2,0x34002422ff76feffdcd,0x34003c66ff76feffd4d,0x3c003ceeff76feffd4a,0x3c803eeeff76feffd0a,0x3e803feeff76feffd08,2,
      0x3f823feeff76feffcc8,0x3fc33feeff76feffcc6,0x3fc37feeff76feffca6,2,2,2,2,0x3c083ceeff76feffd2a,2,0x3c883ceeff76feffd0a,2,2,
      0x34003d76ff76feffd4b,2,0x34103d77ff76feffd0b,0x34113d77ff76feffd0a,2,0x34353d77ff76feffd08,0x343f3d77ff76feffcc8,2,0x363fbd77ff76feffcc6,2,2,0x343d7d77ff76feffcc8,
      2,0x347dfd77ff76feffcc6,2,2,2,0x34403de6ff76feffd4a,0x34c03fe6ff76feffd0a,0x36c03fe6ff76feffd09,0x37c23fe6ff76feffcc9,0x37c33fe6ff76feffcc8,2,0x37e3bfe6ff76feffcc6,
      2,2,2,2,2,0x35c07de6ff76feffcea,2,0x37c17de6ff76feffce8,2,2,0x35c5fde6ff76feffce7,2,
      2,2,0x34043c7eff76feffd4a,0x340c3c7eff76feffd2a,2,0x34143c7fff76feffd0a,0x34153d7fff76feffd08,2,2,0x34353c7fff76feffd08,0x343f3c7fff76feffcc8,2,
      0x363fbc7fff76feffcc6,2,2,2,0x341c7c7eff76feffcea,2,0x343d7c7eff76feffce8,0x343f7c7eff76feffcc8,0x363ffc7eff76feffcc6,0x36bffc7eff76feffca6,2,2,
      2,0x345dfc7eff76feffce7,2,2,2,0x3c442422ff76feffdca,0x3ccc2c22ff76feffd6a,2,2,0x3ccc2caaff76feffd68,0x3ccc2eeaff76feffd28,0x3ccc2feaff76feffd27,
      2,2,0x3ccc2caeff76feffd48,0x3ccc2cbeff76feffd47,0x3cdc3cbfff76feffce7,2,0x3cdc3dbfff76feffce6,2,2,0x3dc46462ff76feffd4a,2,2,
      0x3dc5e462ff76feffd48,0x3dcfe462ff76feffd08,2,2,2,0x3dc465e2ff76feffd48,0x3dc46fe2ff76feffd08,0x3fc46fe2ff76feffd07,0x3fc66fe2ff76feffce7,2,0x3dc46feaff76feffd07,0x3dcc6feeff76feffcc7,
      0x3dcc6ffeff76feffcc6,2,2,2,0x3c5c6426ff76feffd4a,2,2,0x3c5de426ff76feffd48,0x3cdfe426ff76feffd08,2,2,2,
      0x3c5c643eff76feffd48,0x3c5c6c3eff76feffd28,0x3c5c6cbeff76feffd27,0x3cdc6efeff76feffcc7,0x3cdc6ffeff76feffcc6,2,2,2,0x3c5c743fff76feffd08,2,0x3c5c753fff76feffd07,2,
      0x3c443c66ff76feffd4a,0x3c443ceeff76feffd48,0x3cc43eeeff76feffd08,2,2,0x3c4c3ceeff76feffd28,2,0x3c443d76ff76feffd48,2,0x3c543d77ff76feffd08,0x3c553d77ff76feffd07,2,
      2,0x3c443de6ff76feffd48,0x3cc43fe6ff76feffd08,0x3ec43fe6ff76feffd07,0x3fc63fe6ff76feffcc7,0x3fc73fe6ff76feffcc6,2,2,2,2,0x3c443c7eff76feffd48,0x3c4c3c7eff76feffd28,
      2,0x3c543c7fff76feffd08,2,2,0x31002022ff73fbffdce,0x31402022fff3fbffdcc,0x31c02022fff3fbffdac,0x3bc0a0a2fff3fbffda8,0x3bc2a2a2fff3fbffd68,2,0x3bc2a3a2fff3fbffd67,0x3bc2b3e3fff3fbffd07,
      0x3bc2b7e3fff3fbffd06,2,2,2,0x3fc8a8a2fff3fbffd48,2,2,2,0x3bcae0a2fff3fbffd48,2,2,2,
      0x3bc0aae2fff3fbffd48,2,0x3bc0abe2fff3fbffd47,0x3bc0bbe3fff3fbffd07,2,2,2,0x35c06062fff3fbffd4c,0x3fc0e0e2fff3fbffd48,0x3fc2e2e2fff3fbffd08,2,0x3fc2e3e2fff3fbffd07,
      0x3fc2f3e3fff3fbffcc7,2,2,0x3fc8e8e2fff3fbffd08,2,2,0x3fcae0e2fff3fbffd08,2,2,0x3fc0eae2fff3fbffd08,0x3fc0ebe2fff3fbffd07,0x3fc0fbe3fff3fbffcc7,
      2,2,2,0x3dc46462fff3fbffd49,0x3dcc6c62fff3fbffd09,2,0x3dcc6ceafff3fbffd07,0x3dcc6eeafff3fbffce7,2,0x3dcc6ceefff3fbffce7,0x3dcc6cfefff3fbffce6,2,
      2,2,0x35c5e062fff3fbffd49,0x35cfe062fff3fbffd09,0x37efe062fff3fbffd07,0x37ffe062fff3fbffce7,0x37ffe072fff3fbffce6,2,0x37efe262fff3fbffce7,2,2,0x35d7e063fff3fbffce9,
      0x37f7e063fff3fbffce7,0x37ffe063fff3fbffcc7,2,0x37f7e263fff3fbffcc7,2,0x35f7e073fff3fbffce7,0x35ffe073fff3fbffcc7,2,2,0x35d7e173fff3fbffce7,2,2,
      2,0x35c065e2fff3fbffd49,0x35c06fe2fff3fbffd09,0x37c06fe2fff3fbffd08,0x37c26fe2fff3fbffce8,2,0x3dc06feafff3fbffd07,0x3dc86feefff3fbffcc7,2,2,0x3dc86feafff3fbffce7,2,
      0x35c077e3fff3fbffce9,0x37c077e3fff3fbffce8,0x37c277e3fff3fbffcc8,2,0x35c077f3fff3fbffce8,2,0x35c177f3fff3fbffce7,2,2,2,0x31012022ff73fbffdcd,0x31136023ff73fbffd4d,
      0x3333e023ff73fbffd4a,0x33bbe023ff73fbffd0a,2,2,0x333be023ff73fbffd2a,2,0x33b3e223ff73fbffd0a,2,0x33b3e3a3ff73fbffd08,0x33b3f3e3ff73fbffcc8,0x33f3f7e3ff73fbffcc6,2,
      0x37f3f7e3ff73fbffca6,2,0x33b3f7f3ff73fbffcc6,2,0x33b3f7f7ff73fbffca6,2,0x33b3ebe3ff73fbffcc8,0x33f3efe3ff73fbffcc6,2,0x37f3efe3ff73fbffca6,2,2,
      0x3157e023ff73fbffd4a,0x31dfe023ff73fbffd0a,2,2,2,0x35d7e063ff73fbffcea,2,0x3dd7e463ff73fbffce8,2,2,0x35d7e5e3ff73fbffce7,2,
      2,2,0x31376033ff73fbffd4a,0x313f6033ff73fbffd2a,2,2,0x31377037ff73fbffd0a,0x3137743fff73fbffd08,0x313f7c3fff73fbffcc8,0x393f7cbfff73fbffcc6,2,2,
      2,2,0x31377537ff73fbffd08,2,0x31377777ff73fbffcc8,0x333777f7ff73fbffcc6,2,0x33b777f7ff73fbffca6,2,0x317777f7ff73fbffcc6,2,2,
      0x31136133ff73fbffd4b,0x31137137ff73fbffd0b,0x3117753fff73fbffd08,0x311f7d3fff73fbffcc8,0x391f7dbfff73fbffcc6,2,2,2,2,2,0x31137537ff73fbffd0a,2,
      0x31137373ff73fbffceb,0x331373f3ff73fbffce9,2,0x339373f3ff73fbffcc9,2,0x315377f3ff73fbffce8,2,2,2,0x31137773ff73fbffcea,2,0x31002122ff73fbffdcd,
      0x31003363ff73fbffd4d,0x330033e3ff73fbffd4b,0x33803be3ff73fbffd0b,0x3b803febff73fbffd08,2,0x3b883fefff73fbffcc8,0x3b8c3fffff73fbffcc6,0x3b9c3fffff73fbffca6,2,2,2,0x3f883febff73fbffcc8,
      0x3fcc3febff73fbffcc6,0x3fcc7febff73fbffca6,2,2,2,0x3bc0bbe3fff3fbffd07,0x3fc0fbe3fff3fbffcc7,2,2,0x3fc8bbe3fff3fbffcc7,2,2,
      2,0,0x338233e3ff73fbffd0b,0x3bc2b3e3fff3fbffd07,0x3fc2f3e3fff3fbffcc7,2,2,2,0x3bcaf3e3fff3fbffcc7,2,2,0,
      0x33a3b3e3ff73fbffd08,0x33b3f3e3ff73fbffcc8,0x33f7f3e3ff73fbffcc6,2,0x37f7f3e3ff73fbffca6,2,0x33b7f3f3ff73fbffcc6,2,0x33b7f3f7ff73fbffca6,2,0x33abf3e3ff73fbffcc8,0x33eff3e3ff73fbffcc6,
      2,0x37eff3e3ff73fbffca6,2,2,0x33bbb3e3ff73fbffcc8,0x33bfb3f3ff73fbffcc6,2,0x33bfb3f7ff73fbffca6,2,2,0x314037e3ff73fbffd4a,0x31c03fe3ff73fbffd0a,
      0x39c03febff73fbffd08,0x39c83fefff73fbffcc8,0x39cc3fffff73fbffcc6,0x39dc3fffff73fbffca6,2,2,2,0x3dc83febff73fbffcc8,0x3dcc3febff73fbffcc7,2,2,2,
      2,0x35c077e3ff73fbffcea,2,0x3dc477e3ff73fbffce8,2,2,0x35c5f7e3ff73fbffce7,2,2,2,0x31003773ff73fbffd4b,2,
      0x31103777ff73fbffd0b,0x3114377fff73fbffd09,0x311c3f7fff73fbffcc9,0x391c3fffff73fbffcc7,0x399c3fffff73fbffca7,2,2,2,2,0x31353777ff73fbffd08,0x313f3777ff73fbffcc8,2,
      0x333fb777ff73fbffcc6,2,0x33bfb777ff73fbffca6,2,2,0x31377777ff73fbffcc8,0x3337f777ff73fbffcc6,2,0x33b7f777ff73fbffca6,2,0x3177f777ff73fbffcc6,2,
      2,0x31013373ff73fbffd4b,0x31113377ff73fbffd0b,0x3115377fff73fbffd08,0x311d3f7fff73fbffcc8,0x391d3fffff73fbffcc6,0x399d3fffff73fbffca6,2,2,2,2,2,
      0x31353377ff73fbffd09,0x313f3377ff73fbffcc9,2,0x333fb377ff73fbffcc7,2,0x33bfb377ff73fbffca7,2,2,0x31137373ff73fbffceb,0x3333f373ff73fbffce8,2,0x333bf373ff73fbffcc8,
      2,0x33b3f373ff73fbffcc8,2,0x3157f373ff73fbffce8,2,2,2,0x31377373ff73fbffce9,0x313f7373ff73fbffcc9,2,2,0x33412122ff73fbffdca,
      0x33c32322ff73fbffd6a,2,0x33e3a322ff73fbffd68,0x33ebe322ff73fbffd28,0x33efe322ff73fbffd27,2,2,0x33fba322ff73fbffd28,2,2,0x33c323a2ff73fbffd69,0x33c32be2ff73fbffd29,
      0x33c32fe2ff73fbffd28,2,2,0x37c16162ff73fbffd4a,2,2,0x37c5e162ff73fbffd48,0x37cfe162ff73fbffd08,0x37efe162ff73fbffd07,0x37ffe162ff73fbffce7,0x37ffe172ff73fbffce6,2,
      2,2,0x37c165e2ff73fbffd48,0x37c16fe2ff73fbffd08,0,2,2,0x33536123ff73fbffd4a,0x3373e123ff73fbffd48,0x33fbe123ff73fbffd08,2,2,
      0x337be123ff73fbffd28,2,0x3357e123ff73fbffd48,0x33dfe123ff73fbffd08,2,2,2,2,0x33536133ff73fbffd49,0x33537137ff73fbffd09,2,0x33537537ff73fbffd08,
      2,0x33413363ff73fbffd4a,0x334133e3ff73fbffd49,0x33c13be3ff73fbffd09,2,2,0x334137e3ff73fbffd48,0x33c13fe3ff73fbffd08,2,2,2,0x33413773ff73fbffd48,
      2,0x33513777ff73fbffd08,2,2,0x33413373ff73fbffd49,0x33513377ff73fbffd09,2,0x33753377ff73fbffd07,0x337f3377ff73fbffcc7,2,0x337fb377ff73fbffcc6,2,
      2,0x30102022ff37faffdee,0x30142022ff3ffaffdec,0x301c2022ff3ffaffdcc,0x383ca02aff3ffaffdc8,0x383ea02aff3ffaffda8,2,0x38bee02aff3ffaffd68,2,2,2,0x3cbca82aff3ffaffd68,
      2,2,2,0x383ca82eff3ffaffd88,2,2,0x341c6026ff3ffaffd6c,0x3c3ce02eff3ffaffd68,0x3c3ee02eff3ffaffd48,2,0x3cbee02eff3ffaffd28,2,
      2,0x3cbce82eff3ffaffd28,2,2,0x3c3ce82eff3ffaffd48,2,0x345de026ff3ffaffd69,0x34dfe026ff3ffaffd29,0x36ffe026ff3ffaffd27,0,0x37ffe226ff3ffaffce7,0x37ffe326ff3ffaffce6,
      2,2,2,0x355fe027ff3ffaffd09,0x377fe027ff3ffaffd07,0,0x37ffe227ff3ffaffcc7,2,2,0x375fe127ff3ffaffd07,0x37dfe327ff3ffaffcc7,2,
      0x37dfe3a7ff3ffaffcc6,2,2,0x355fe137ff3ffaffd07,0x355ff137ff3ffaffce7,0x355ff537ff3ffaffce6,2,2,0x35dde066ff7ffaffce9,2,0x37dde166ff7ffaffce7,2,
      2,2,2,0x3c5c6426ff3ffaffd69,0x3cdc6c26ff3ffaffd29,2,0x3cdc6caeff3ffaffd27,0x3cdc6eeeff3ffaffce7,0x3cdc6feeff3ffaffce6,2,2,0,
      0x3ddc6466ff7ffaffce9,2,2,0x3ddc65e6ff7ffaffce7,2,2,2,0x3c5c7c66ff3ffeffce9,0x3c5c7ceeff3ffeffce7,2,0,0x3c5c7d76ff3ffeffce7,
      2,0x3c5c7d77ff3ffeffcc7,0x3c5d7d77ff3ffeffcc6,2,0x3c5c7de6ff3ffeffce7,2,2,0,0x341c643eff3ffaffd69,0x341c6c3eff3ffaffd49,0x3c1c6cbeff3ffaffd47,0x3c9c6efeff3ffaffce7,
      2,2,2,0x3c9c6cbeff3ffaffd27,2,0x341c743fff3ffaffd29,0x341d753fff3ffaffd27,2,0x351f753fff3ffaffce7,2,2,0x341c753fff3ffaffd28,
      2,0x341c7c7eff3ffeffce9,0x3c1c7cfeff3ffeffce7,2,0x3c9c7cfeff3ffeffcc7,2,0x341c7d7eff3ffeffce8,2,2,0,0x30112022ff37faffded,0x31136023ff37faffd6d,
      0x3333e023ff37faffd6a,0x33bbe023ff37faffd2a,2,2,0x333be023ff37faffd4a,2,0x33b3e223ff37faffd2a,2,0x33b3e3a3ff37faffd28,0x33b3f3e3ff37fbffcc8,0x33f3f7e3ff37fbffcc6,2,
      2,0x33b3f7f3ff37fbffcc6,2,0x33b3f7f7ff37fbffca6,2,0,0x33b3ebe3ff37faffce8,0x33f3efe3ff37faffce6,2,0x37f3efe3ff77faffca6,2,2,
      2,0x3157e023ff37faffd6a,0x31dfe023ff37faffd2a,2,2,0x355fe027ff37faffd0a,2,0x3d5fe427ff37faffd08,0x3ddfec27ff37faffcc8,2,0x3ddfecafff37faffcc6,2,
      0,2,0x355fe43fff37faffd07,0x355fec3fff37faffce7,2,0x355ff43fff37faffce7,0x355ff53fff37faffce6,2,2,0x35d7e063ff77faffcea,2,0x3dd7e463ff77faffce8,
      2,2,0x35d7e5e3ff77faffce7,2,2,2,2,0x33536123ff37faffd6a,0x33d36323ff37faffd2a,2,0x33d363a3ff37faffd29,0x33d36be3ff37faffce9,
      0x33d36fe3ff37faffce8,2,0x3bd36febff37faffce6,2,0x3bdb6fefff37faffca6,2,2,0x3fdb6febff37faffca6,0x3fdf6febff37faffca5,0x3fdf6fefff37faffc85,0x3fdf6fffff37faffc84,2,
      2,0x37d36163ff77faffcea,2,0x3fd76563ff77faffce7,2,2,2,0x37d365e3ff77faffce8,2,2,2,0x33537363ff37fbffcea,
      0x335373e3ff37fbffce9,2,0x335377e3ff37fbffce8,2,2,0x33537773ff37fbffce8,2,0x33537777ff37fbffcc8,0x3357777fff37fbffcc6,2,2,0,
      0x31136133ff37faffd6b,0x31137137ff37faffd2b,0x3117753fff37faffd28,0x311f7d3fff37faffce8,0x391f7dbfff37faffce6,2,0x3d9f7dbfff37faffca6,0x3ddf7dbfff37faffca5,2,2,2,2,
      0x351f753fff37faffce8,2,0x3d5f753fff37faffce6,0x3ddf7d3fff37faffca6,2,0x3ddf7dbfff37faffca5,2,2,0x31137537ff37faffd2a,2,0x31137373ff37fbffceb,0x331373f3ff37fbffce9,
      2,0x339373f3ff37fbffcc9,2,0x315377f3ff37fbffce8,2,2,2,0x31137773ff37fbffcea,2,0,0x30352032ff37faffdea,0x303f2032ff37faffdaa,
      2,0x323fa032ff37faffda8,0x32bfe032ff37faffd68,0x32ffe032ff37faffd67,0x37ffe072ff77faffce7,0x37ffe172ff77faffce6,2,2,2,2,2,0x33bfa232ff37faffd48,
      2,2,2,0x343d6036ff37faffd6a,2,0x347de036ff37faffd68,0x34ffe036ff37faffd28,0x36ffe036ff37faffd27,0x37ffe236ff37faffce7,0x37ffe336ff37faffce6,2,2,
      2,0x35fde076ff77faffce8,2,2,2,2,2,0x343d643eff37faffd68,0x343d6c3eff37faffd48,2,0x343d7c7eff37feffce8,2,
      0x343d7d7eff37feffce7,2,2,0,0x31376033ff37faffd6a,0x3337e033ff37faffd68,0x33bfe033ff37faffd28,2,2,0x33b7e233ff37faffd28,2,2,
      0x3177e033ff37faffd68,0x31ffe033ff37faffd28,2,2,0x35f7e073ff77faffce8,2,2,2,2,2,0x31376133ff37faffd69,0x31377373ff37fbffce9,
      0x333773f3ff37fbffce7,2,0x33b773f3ff37fbffcc7,2,2,0x31377773ff37fbffce8,2,0,0x30353037ff37faffd8a,0x3035343fff37faffd88,0x303d3c3fff37faffd48,2,
      2,0x34353c7fff37feffd08,2,2,2,0,0x30353137ff37faffd89,0x31353377ff37fbffd09,0x333533f7ff37fbffd07,0x33b53bf7ff37fbffcc7,2,2,
      0x33b733f7ff37fbffcc7,2,0x33b7b3f7ff37fbffcc6,2,2,0x33753377ff37fbffd07,0x33f73377ff37fbffcc7,2,0x33f7b377ff37fbffcc6,2,2,0,
      0x30353537ff37faffd88,0x34353d77ff37feffd08,2,2,2,0,0x31353777ff37fbffd08,2,2,2,0,0x35103022ff32faffdce,
      0x3d543422ff32faffdca,0x3ddc3c22ff32faffd6a,2,2,0x3ddc3caaff32faffd68,0x3ddc3eeaff32faffd28,0x3ddc3feaff32faffd27,0x3ddc3febff32fbffce7,2,0,2,0x3ddc3caeff32faffd48,
      0x3ddc3cbeff32faffd47,0x3ddc3cbfff32faffd27,2,0x3dd47462ff72faffd4a,2,0x3dd5f462ff72faffd48,0x3ddff462ff72faffd08,2,2,0x3dd7f463ff73faffce8,2,2,
      0,0x3dd475e2ff72faffd48,0x3dd47fe2ff72faffd08,0x3fd47fe2ff72faffd07,0x3fd67fe2ff72faffce7,2,0x3dd47feaff72faffd07,0x3ddc7feeff72faffcc7,0x3ddc7ffeff72faffcc6,0x3ddc7fffff72faffca6,0x3ddd7fffff72faffca5,2,
      2,0x3dd477e3ff72fbffce8,0x3fd477e3ff72fbffce7,0x3fd677e3ff72fbffcc7,2,2,0,2,0x3d5c7426ff36faffd4a,2,0x3d5df426ff36faffd48,0x3ddff426ff36faffd08,
      2,2,0x3d5ff427ff37faffce8,2,2,0,0x3d5c743eff36faffd48,0x3d5c7c3eff36faffd28,0x3d5c7cbeff36faffd27,0x3ddc7efeff36faffcc7,0x3ddc7ffeff36faffcc6,2,
      2,2,0x3d5c743fff36faffd28,2,2,0x3d543c66ff32feffd4a,0x3d543ceeff32feffd48,0x3dd43eeeff32feffd08,2,2,0x3d5c3ceeff32feffd28,2,
      0x3d543de6ff32feffd48,0x3dd43fe6ff32feffd08,0x3fd43fe6ff32feffd07,0x3fd63fe6ff32feffce7,2,2,0x3d543fe7ff32ffffce8,0x3f543fe7ff32ffffce7,2,2,0,0x3d543c7eff32feffd48,
      0x3d5c3c7eff32feffd28,2,0x3d543c7fff32feffd28,2,0,0x37513122ff32faffdca,0x37d33322ff32faffd6a,2,0x37f3b322ff32faffd68,0x37fbf322ff32faffd28,0x37fff322ff32faffd27,0x37fff326ff36faffce7,
      2,2,2,0x37fbb322ff32faffd48,2,0x37d333a2ff32faffd69,0x37d33be2ff32faffd29,0x37d33fe2ff32faffd28,0x37d33fe6ff32feffce8,2,0,2,
      0x37d17162ff72faffd4a,2,0x37d5f162ff72faffd48,0x37dff162ff72faffd08,2,2,0x37ddf166ff76faffce8,2,2,2,0x37d175e2ff72faffd48,0x37d17fe2ff72faffd08,
      0,2,0x37d17de6ff72feffce8,2,2,0,2,0x37537123ff33faffd4a,0x3773f123ff33faffd48,0x37fbf123ff33faffd08,2,2,
      0x377bf123ff33faffd28,2,0x3757f123ff33faffd48,0x37dff123ff33faffd08,2,2,0x375ff127ff37faffce8,2,2,2,0x37537133ff33faffd49,0x37537137ff33faffd29,
      2,0,0x37513363ff32fbffd4a,0x375133e3ff32fbffd49,0x37d13be3ff32fbffd09,2,2,0x375137e3ff32fbffd48,0x37d13fe3ff32fbffd08,2,2,0x37513fe7ff32ffffce8,
      2,2,0,0x37513373ff32fbffd49,0x37513377ff32fbffd29,2,0,0x35353032ff32faffdca,0x353f3032ff32faffd8a,2,0x373fb032ff32faffd88,0x37bff032ff32faffd48,
      0x37fff032ff32faffd47,0x37fff072ff72faffd07,2,2,2,0x37bfb232ff32faffd48,2,2,0x353d7036ff36faffd4a,2,0x357df036ff36faffd48,0x35fff036ff36faffd08,
      0x37fff036ff36faffd07,0x37fff236ff36faffce7,2,2,0x35fdf076ff76faffce8,2,2,2,0x353d743eff36faffd48,0x353d7c3eff36faffd28,2,0x353d7c7eff36feffce8,
      2,2,0,2,0x35377033ff33faffd4a,0x3737f033ff33faffd48,0x37bff033ff33faffd08,2,2,0x37b7f233ff33faffd08,2,2,
      0x3577f033ff33faffd48,0x35fff033ff33faffd08,2,2,0x35f7f073ff73faffce8,2,2,2,0x35377133ff33faffd49,0x35377373ff33fbffce9,0x373773f3ff33fbffce7,2,
      0x37b773f3ff33fbffcc7,2,2,0,0,0x35353037ff32faffd8a,0x3535343fff32faffd88,0x353d3c3fff32faffd48,2,2,0x35353c7fff32feffd28,2,
      2,0,0x35353137ff32faffd89,0x35353377ff32fbffd29,0x373533f7ff32fbffd27,0x37b53bf7ff32fbffce7,2,2,0x37b733f7ff32fbffce7,2,0x37b7b3f7ff32fbffce6,0x37bff3f7ff32fbffca6,
      0x37fff3f7ff32fbffca5,0x37fff3f7ff72fbffc85,2,2,2,0,0x35103532ff32faffdcb,0x35103d76ff32feffd4b,0x3d103dfeff32feffd48,0x3d903ffeff32feffd08,0x3f903ffeff32feffd07,0x3f923ffeff32feffce7,
      2,2,0x3d183dfeff32feffd28,2,0x3d983dfeff32feffd08,2,2,0x35503df6ff32feffd49,0x35d03ff6ff32feffd09,0x37d03ff6ff32feffd08,0x37d23ff6ff32feffce8,2,
      2,0x35d07df6ff72feffce9,2,2,2,0x35143d7eff32feffd49,0x351c3d7eff32feffd29,2,0x351c7d7eff36feffce9,2,2,2,
      0,0x35103773ff32fbffd4b,0x371037f3ff32fbffd49,0x37903ff3ff32fbffd09,0x3f903ffbff32fbffd07,0x3f983fffff32fbffcc7,0x3f9c3fffff32fbffcc6,2,2,0x3f983ffbff32fbffce7,2,2,
      0x379237f3ff32fbffd09,2,2,0x355037f3ff32fbffd49,0x35d03ff3ff32fbffd09,0x3dd03ffbff32fbffd07,0x3dd83fffff32fbffcc7,0x3ddc3fffff32fbffcc6,2,2,0x3dd83ffbff32fbffce7,2,
      2,0x35d077f3ff72fbffce9,2,2,2,0x35113773ff32fbffd4a,0x35137773ff33fbffcea,0x3733f773ff33fbffce7,2,0x373bf773ff33fbffcc7,2,0x37b3f773ff33fbffcc7,
      2,0x3557f773ff33fbffce7,2,2,2,0,0,0x35103537ff32faffd8b,0x3514353fff32faffd89,0x351c3d3fff32faffd49,0x3d1c3dbfff32faffd47,0x3d9c3fffff32faffce7,
      0x3ddc3fffff32faffce6,0x3ddc7fffff72faffca6,2,2,0x3f9c3fffff32faffce6,0x3f9e3fffff32faffcc6,2,2,0x3d9c3dbfff32faffd27,2,2,0x351c753fff36faffd29,
      2,2,2,0x35113537ff32faffd8a,0x35137537ff33faffd2a,0x3733f537ff33faffd27,0x37bbf537ff33faffce7,2,2,0x373bf537ff33faffd07,2,0x37b3f737ff33faffce7,
      2,0x37b3f7b7ff33faffce6,0x37b3fff7ff33faffca6,0x37f3fff7ff33faffca5,0x37f3fff7ff73faffc85,2,2,0x3557f537ff33faffd27,0x35dff537ff33faffce7,2,2,0x355ff537ff37faffce7,
      2,2,0x35d7f577ff73faffcc7,2,0x35d7f5f7ff73faffcc6,2,2,0
    ] = some [] := by decide +kernel

private theorem chunk_31 :
    checkFlat 20 28 true 0xa000808bfaabebff 18 14 5 [
      0x2c002022feeefeffdce,0x2c402022ffeefeffdcc,0x2d402022ffefffffd6c,0x2d412022ffffffffd6a,0x2d512022ffffffffd4a,2,0x2d536023ffffffffcea,0x2f73e023ffffffffce7,2,0x2f7be023ffffffffcc7,2,2,
      0x2d57e023ffffffffce8,2,2,2,0x2d536133ffffffffce8,2,2,0x2d402122ffefffffd6b,0x2d403363ffefffffceb,0x2f4033e3ffefffffce9,2,2,
      0x2d4037e3ffefffffce9,2,2,0x3d403773ffefffffce8,2,2,0x3d503773ffefffffcc8,2,0x2d413373ffefffffce9,2,2,0x3f412122ffefffffd68,
      0x3fc32322ffefffffd08,2,2,0x3fc323a2ffefffffd07,0x3fc32be2ffefffffcc7,0x3fc32fe2ffefffffcc6,2,2,0x3f513122ffefffffd28,2,2,0x3f536123ffefffffce8,
      2,2,2,0x3f536133ffefffffce7,2,0x3f413363ffefffffce8,0x3f4133e3ffefffffce7,2,2,2,0x3f413373ffefffffce7,2,
      0x2dc06062ffeefeffd4c,0x2fc0e0e2ffeefeffd49,0x2fc2e2e2ffeefeffd09,0x2fe3e2e2ffeefeffd07,2,0x2ffbe2e2ffeefeffcc7,2,2,0x2fc2e3e2ffeefeffd08,2,0x2fcae0e2ffeefeffd09,0x2febe0e2ffeefeffd07,
      2,0x2ffbe0e2ffeefeffce7,2,2,0x2fc0eae2ffeefeffd09,0x2fc0ebe2ffeefeffd08,2,0x2fc0eeeaffeefeffd07,0x2fc0feeeffeefeffcc7,2,2,0x2fc8eeeeffeefeffcc7,
      2,2,0x3fc16162ffeefeffd48,0x3fc36362ffeefeffd08,2,0x3fc363e2ffeefeffd07,0x3fc36be2ffeefeffce7,2,0x3fd17162ffeefeffd08,2,2,2,
      2,0x2dc5e062ffeefeffd49,0x2dcfe062ffeefeffd09,0x2fefe062ffeefeffd07,0x2fffe062ffeefeffce7,2,0x2fefe262ffeefeffce7,2,0x2defe06affeefeffd07,0x2dffe06affeefeffce7,2,0x2defe86effeefeffcc7,
      2,2,2,0x2ddde066ffeefeffce9,0x2dfde06effeefeffce7,0x2dffe06effeefeffcc7,0x2fffe06effeefeffcc6,0x2fffe26effeefeffca6,2,0x2dfde86effeefeffcc7,2,2,
      2,0x2dc065e2ffeefeffd49,0x2dc06fe2ffeefeffd09,0x2fc06fe2ffeefeffd08,0x2fc26fe2ffeefeffce8,2,0x2dc06feaffeefeffd08,0x2dc86feeffeefeffcc8,0x2dcc6ffeffeefeffcc6,2,0x2ddc6ffeffeefeffca6,2,
      2,2,0x2dc07de6ffeefeffce9,0x2dc07deeffeefeffce8,0x2dc87deeffeefeffcc8,2,0x3dc07df6ffeefeffce7,2,0x3dd07df6ffeefeffcc7,2,2,0x2c042022fefefeffdcc,
      0x2c142022fefffeffd8c,0x2c152022fffffeffd8a,0x2d152022ffffffffd4a,0x2d152122ffffffffd49,0x2d153363ffffffffcc9,0x2f1533e3ffffffffcc7,2,2,0x2d5537e3ffffffffcc6,2,2,2,
      0x3d153773ffffffffcc6,2,0x3d153777ffffffffca6,0x3d15377fffffffffca5,2,0,0x2d153373ffffffffcc8,0x2d153377ffffffffca8,0x2d15377fffffffffca6,2,0x2d153f7fffffffffc86,0x2d153fffffffffffc85,
      0x2d953fffffffffffc65,2,2,0x2d176023fffffeffd0a,0x2f37e023fffffeffd07,0x2fbfe023fffffeffcc7,0x2fbfe02bfffffeffcc6,2,2,0x2f3fe023fffffeffce7,0x2f3fe02bfffffeffce6,0x2f3fe82ffffffeffca6,
      2,2,0x2fb7e223fffffeffcc7,2,2,0x2d57e023fffffeffd08,0x2ddfe023fffffeffcc8,0x2dffe02bfffffeffcc6,0,2,0x2fdfe0a3fffffeffcc6,0x2fdfe2a3fffffeffca6,
      0x2fdfe3a3fffffeffca5,2,2,0x2dd7e063fffffeffcc8,0x2fd7e0e3fffffeffcc6,0x2fd7e2e3fffffeffca6,0x2fd7e3e3fffffeffca5,2,2,2,2,0x2d176133fffffeffd08,
      0x2d177137fffffeffcc8,0x2d17753ffffffeffcc6,2,2,0x3d177537fffffeffcc6,2,0,2,0x3c352032fefffeffd88,0x3c3f2032fefffeffd48,2,2,
      0x3d376033fefffeffd08,2,2,2,0x3d376133fefffeffd07,2,0x3d353032fefffeffd48,2,2,0x3c353037fefffeffd28,2,0x3c353137fefffeffd27,
      2,2,0x2c1c6026fefefeffd4c,0x2c3ce02efefefeffd49,0x2c3ee02efefefeffd29,0x2e3fe02efefefeffd27,0x2f3fe02ffefffeffcc7,2,2,0x2f3fe02ffffffeffcc6,0x2f3fe02fffffffffca6,0x2f3fe12fffffffffca5,
      2,0x2fbfe22efefefeffcc7,2,2,2,0x2cbee02efefefeffd09,0x2ebfe02efefefeffd07,2,0x2fbfe22efefefeffcc7,2,2,2,
      0x2c3ce82efefefeffd29,0x2c3cecaefefefeffd27,0x2c3cfceefefefeffce7,2,2,0x2cbceeeefefefeffcc7,2,2,2,0x3c3d6036fefefeffd48,0x3c3f6036fefefeffd28,2,
      2,0x3d3d7036fefefeffd08,2,2,0x3c3d7037fefefeffd08,0x3c3d7137fefefeffd07,2,2,0x2c5de026fefefeffd49,0x2cdfe026fefefeffd09,0x2effe026fefefeffd07,0,
      0x2fffe226fefefeffcc7,2,2,0x2edfe0a6fefefeffd07,0x2fdfe2a6fefefeffcc7,2,0x2fdfe3a6fefefeffcc6,2,2,2,0x2ddde066fefefeffce9,0x2fdde0e6fefefeffce7,
      2,2,2,2,0x2c1c643efefefeffd49,0x2c1c6c3efefefeffd29,0x2c1c6cbefefefeffd28,0x2c9c6efefefefeffcc8,0x2cdc6ffefefefeffcc6,2,0x2ddc6ffefefefeffca6,2,
      0x2e9c6ffefefefeffcc6,2,2,2,0x2c1c743ffefefeffd09,0x2c1d753ffefefeffd07,2,2,0x3c1c753ffefefeffd07,2,0x3d1c753ffefefeffce7,2,
      0x2c1c7c7efefefeffce9,0x2c1c7cfefefefeffce8,2,0x3c1c7d7efefefeffce7,2,0x3d1c7d7efefefeffcc7,2,2,0x2c002422feeefeffdcd,0x2c003c66feeefeffd4d,0x2c003ceefeeefeffd4b,0x2c803eeefeeefeffd0b,
      0x2e803feefeeefeffd09,2,0x2f823feefeeefeffcc9,2,0x2fa3bfeefeeefeffcc6,2,2,2,0x2ec0beeefeeefeffd08,0x2fc0feeefeeefeffcc8,2,0x2fc5feeefeeefeffcc6,
      2,2,0x2fc2beeefeeefeffcc8,2,0x2fe3beeefeeefeffcc6,2,2,2,0x2c083ceefeeefeffd2b,0x2c2cbceefeeefeffd28,0x2c3cfceefeeefeffce8,2,
      0x2c7dfceefeeefeffce6,2,0x2dfdfceefeeefeffca6,0x2ffdfceefeeefeffca5,2,2,0x2c3ebceefeeefeffce8,2,0x2e3fbceefeeefeffce6,2,2,0x2caefceefeeefeffcc8,
      0x2ceffceefeeefeffcc6,2,0x2deffceefeeefeffca6,2,0x2eaffceefeeefeffcc6,2,2,0x2eeefceefeeefeffcc6,0x2feefceefeeefeffca6,2,2,0x3c003d76feeefeffd4a,
      2,0x3c103d77feeefeffd0a,0x3c113d77feeefeffd09,2,2,0x3d103d76feeefeffd0a,2,2,0x2c403de6feeefeffd4a,0x2cc03fe6feeefeffd0a,0x2ec03fe6feeefeffd09,0x2fc23fe6feeefeffcc9,
      0x3fc33fe6ffeefeffcc6,0x3fd33fe6ffeefeffca6,2,2,2,0x2fe3bfe6feeefeffcc6,2,2,2,0x2ec0bfe6feeefeffd08,0x2fc2bfe6feeefeffcc8,2,
      0x2fe3bfe6feeefeffcc6,2,2,2,2,0x2dc07de6feeefeffcea,0x2fc0fde6feeefeffce8,2,2,2,0x2dc5fde6feeefeffce7,2,
      2,2,0x2c043c7efeeefeffd4a,0x2c0c3c7efeeefeffd2a,0x2c2cbc7efeeefeffd28,0x2c3ebc7efeeefeffce8,2,0x2e3fbc7efeeefeffce6,2,2,0x2caefc7efeeefeffcc8,0x2ceffc7efeeefeffcc6,
      2,0x2deffc7efeeefeffca6,2,0x2eaffc7efeeefeffcc6,2,2,2,0x2c143c7ffeeefeffd0a,0x2c153d7ffeeefeffd08,2,2,2,
      0x2c1c7c7efeeefeffcea,0x2c3cfc7efeeefeffce8,0x2c3efc7efeeefeffcc8,0x2e3ffc7efeeefeffcc6,2,2,2,2,0x2c5dfc7efeeefeffce7,2,2,2,
      0x3c442422feeefeffdca,0x3d543422feeefeffd6a,2,2,0x3d543532feeefeffd68,0x3d543773feeeffffce8,2,0x3d5437f3feeeffffce7,2,0x3d553773feeeffffce7,2,0x3d543773ffeeffffce7,
      0x3d543773ffefffffcc7,2,0x3d543537feeefeffd28,0x3d54353ffeeefeffd27,0x3d5c3d3ffeeefeffce7,0x3d5c3dbffeeefeffce6,2,2,0x3d553537feeefeffd27,0x3d577537feeffeffcc7,2,0x3d57f537feeffeffcc6,
      2,2,0x3dc46462feeefeffd4a,2,2,0x3dc5e462feeefeffd48,0x3dcfe462feeefeffd08,2,2,2,0x3dc465e2feeefeffd48,0x3dc46fe2feeefeffd08,
      0x3fc46fe2feeefeffd07,0x3fc66fe2feeefeffce7,2,0x3dc46feafeeefeffd07,0x3dcc6feefeeefeffcc7,0x3dcc6ffefeeefeffcc6,2,2,2,0x3c5c6426feeefeffd4a,2,2,
      0x3c5de426feeefeffd48,0x3cdfe426feeefeffd08,2,2,2,0x3c5c643efeeefeffd48,0x3c5c6c3efeeefeffd28,0x3c5c6cbefeeefeffd27,0x3cdc6efefeeefeffcc7,0x3cdc6ffefeeefeffcc6,2,2,
      2,0x3c5c743ffeeefeffd08,2,0x3c5c753ffeeefeffd07,2,0x3c443c66feeefeffd4a,0x3c443ceefeeefeffd48,0x3cc43eeefeeefeffd08,2,2,0x3c4c3ceefeeefeffd28,2,
      0x3c443d76feeefeffd48,2,0x3c543d77feeefeffd08,0x3c553d77feeefeffd07,2,2,0x3c443de6feeefeffd48,0x3cc43fe6feeefeffd08,0x3ec43fe6feeefeffd07,0x3fc63fe6feeefeffcc7,2,2,
      2,2,0x3c443c7efeeefeffd48,0x3c4c3c7efeeefeffd28,2,0x3c543c7ffeeefeffd08,2,2
    ] = some [] := by decide +kernel

private theorem chunk_32 :
    checkFlat 20 25 true 0xa000808bfaabebff 18 14 5 [
      0x28802022feeafaffe0e,0x28c02022ffeafaffe0c,0x29c02022ffebfbffdac,0x29c12022fffbfbffdaa,0x29d12022fffffbffd6a,0x29d52022fffffbffd69,0x2ddd6026fffffbffce9,0x2dfde02efffffbffce6,0x2dffe02efffffbffcc6,0x2fffe02efffffbffcc5,0x2fffe22efffffbffca5,2,
      0x2dffe02efffffbffcc6,0x2fffe02efffffbffcc5,0x2fffe22efffffbffca5,2,0x2dfde82efffffbffcc6,2,0x2ddde026fffffbffce8,0x2ddfe026fffffbffcc8,0x2fffe026fffffbffcc6,0,0x2fffe226fffffbffca6,0x2fffe3a6fffffbffca4,
      2,0x2fffebe6fffffbffc64,0x2fffefe6fffffbffc63,2,2,0x3ddd6426fffffbffce7,0x3ddd7426fffffbffcc7,0x3ddd7536fffffbffcc5,2,2,2,0x2ddd643efffffbffce6,
      0x2ddd6c3efffffbffcc6,0x2ddd6cbefffffbffcc5,0x2ddd6efefffffbffc85,0x2ddd6ffefffffbffc84,2,2,0x2ddd743ffffffbffca6,0x2ddd753ffffffbffca5,2,2,2,2,
      0x29d36023fffbfbffd2a,0x2bf3e023fffbfbffd27,0x2bfbe023fffbfbffd07,2,0x2bfbe023fffbfbffd07,2,0x2bf3e223fffbfbffd07,2,0x29d7e023fffbfbffd28,0x29dfe023fffbfbffd08,0x29ffe02bfffbfbffd06,0,
      0x29ffe82ffffbfbffcc6,2,2,2,2,0x29d36133fffbfbffd28,0x29d37137fffbfbffce8,2,0x39d37537fffbfbffce6,2,0x3dd37537fffbfbffcc6,0x3dd77537fffbfbffcc5,
      0x3ddf7537fffffbffc85,2,0,0x29d37373fffbfbffcc8,0x2bd373f3fffbfbffcc6,0x2bd37bf3fffbfbffca6,2,0,0x29d377f3fffbfbffcc6,0x29d37ff3fffbfbffca6,0x29d37ffbfffbfbffca5,2,
      2,0x39d37773fffbfbffcc6,2,0x3dd37773fffbfbffca6,0x3dd77773fffbfbffca5,2,0x29c02122ffebfbffdab,0x29c03363ffebfbffd2b,0x2bc033e3ffebfbffd29,0x2bc03be3ffebfbffd09,0x2bc03febffebfbffd07,0x2fc03fefffebffffca7,
      0x2fc43fffffebffffca5,0x2fd43fffffebffffc85,2,2,0x3fc43fefffebffffca5,0x3fd43fefffebffffc85,2,2,0,0x2bc83fefffebfbffcc7,0x2bcc3fffffebfbffcc5,0x2bdc3fffffebfbffca5,
      2,2,2,0x2bc233e3ffebfbffd09,0x2be3b3e3ffebfbffd06,0x2bf3f3e3ffebfbffcc6,0x2bf7f3e3ffebfbffcc5,2,2,0x2bebf3e3ffebfbffcc6,0x2beff3e3ffebfbffcc5,2,
      2,0x2bfbb3e3ffebfbffcc6,2,2,0x29c037e3ffebfbffd29,0x29c03fe3ffebfbffd09,0x29c03febffebfbffd08,0x29c83fefffebfbffcc8,0x29cc3fffffebfbffcc6,0x29dc3fffffebfbffca6,2,2,
      0x29ecbfefffebfbffcc5,2,0x29febfefffebfbffc85,2,2,0x29eeffefffebfbffc85,0x29efffefffebfbffc84,0x29ffffefffebfbffc64,2,2,2,0x39c03773ffebfbffd28,
      2,0x39d03777ffebfbffce8,0x39d4377fffebfbffce6,0x39dc3f7fffebfbffca6,2,2,2,2,0x3dd03773ffebfbffce8,0x3dd43773ffebfbffce7,2,2,
      0x29c13373ffebfbffd29,0x29d13377ffebfbffce9,0x29d5377fffebfbffce6,0x29dd3f7fffebfbffca6,2,2,2,2,2,0x29d37373ffebfbffcc9,0x2bf3f373ffebfbffcc6,0x2bfbf373ffebfbffca6,
      2,0x2bfbf373ffebfbffca6,2,0,0x29d7f373ffebfbffcc7,0x29dff373ffebfbffca7,0x29fff37bffebfbffca5,0,2,2,2,0x3bc12122ffebfbffda8,
      0x3bc32322ffebfbffd68,2,0x3bc323a2ffebfbffd67,0x3bc32be2ffebfbffd27,0x3bc32fe2ffebfbffd26,0x3fc33fe6ffebffffca6,0x3fc33ff6ffebffffca5,2,2,0x3fc73fe6ffebffffca5,2,0,
      2,0x3fd13122ffebfbffd48,2,2,2,0x3bd36123ffebfbffd28,2,2,2,0x3bd36133ffebfbffd27,0x3bd37137ffebfbffce7,2,
      0x3bd37537ffebfbffce6,2,0x3bc13363ffebfbffd28,0x3bc133e3ffebfbffd27,0x3bc13be3ffebfbffd07,2,2,2,0x3bc13373ffebfbffd27,0x3bd13377ffebfbffce7,2,2,
      0x2dc06062ffeafaffd8c,0x3fc16162ffeafaffd88,0x3fc36362ffeafaffd48,2,0x3fc363e2ffeafaffd47,0x3fc36be2ffeafaffd27,2,0x3fd17162ffeafaffd48,2,2,0x3fd36163ffebfaffd08,2,
      2,0x3fd36173ffebfaffd07,0x3fd37177ffebfaffcc7,2,0x3fd37577ffebfaffcc6,2,0x3fd36163fffbfaffd07,0x3fd36163fffffaffce7,0x3fd76163fffffaffce6,0x3fdf6167fffffaffca6,2,2,
      0x3fc17363ffeafbffd08,0x3fc173e3ffeafbffd07,0x3fc17be3ffeafbffce7,2,2,0x3fc17373ffeafbffd07,0x3fd17377ffeafbffcc7,2,2,0,0x3dc46462ffeafaffd89,0x3dd47462ffeafaffd49,
      2,0x3dd47572ffeafaffd47,0x3dd47773ffeafbffce7,2,0x3dd57773ffeafbffce6,0x3dd77773ffebfbffca6,2,0x3dd77773fffbfbffca5,2,0,0x3dd47577ffeafaffd07,0x3dd4757fffeafaffd06,
      0x3ddc7d7fffeafaffcc6,0x3ddc7dffffeafaffcc5,0x3ddc7fffffeafaffca5,0x3fdc7fffffeafaffca4,0x3fde7fffffeafaffc84,2,2,0x3dd57577ffeafaffd06,0x3dd77577ffebfaffcc6,2,0x3dd77577fffbfaffcc5,2,
      0x3ddc6466ffeefaffd09,2,2,0x3ddc647effeefaffd07,0x3ddc6c7effeefaffce7,0x3ddc6cfeffeefaffce6,0x3ddc6efeffeefaffcc6,2,0x3ddc747fffeefaffcc7,2,0x3ddc757fffeefaffcc6,2,
      0x3ddc6466fffefaffd08,0x3ddc6466fffffaffce8,0x3ddd6466fffffaffce7,0x3ddf6467fffffaffca7,2,0x3ddf6577fffffaffca5,2,2,0x3dc47c66ffeafeffd09,0x3dc47ceeffeafeffd07,0x3dc47eeeffeafeffce7,2,
      0x3dcc7ceeffeafeffce7,2,0x3dc47d76ffeafeffd07,2,0x3dd47d77ffeafeffcc7,0x3dd57d77ffeafeffcc6,2,2,0x3dc47c7effeafeffd07,0x3dcc7c7effeafeffce7,2,0x3dd47c7fffeafeffcc7,
      2,2,0,0x2dc5e062ffeafaffd89,0x2dcfe062ffeafaffd49,0x2fefe062ffeafaffd47,0x2fffe062ffeafaffd27,2,0x2fefe262ffeafaffd27,2,0x2defe06affeafaffd47,0x2dffe06affeafaffd27,
      2,0x2defe86effeafaffd07,2,2,0x2dd7e063ffebfaffd09,0x2ff7e063ffebfaffd07,0x2fffe063ffebfaffce7,0x2fffe06bffebfaffce6,0x2fffe86fffebfaffca6,2,2,0x2ff7e263ffebfaffce7,
      2,2,0x2dd7e173ffebfaffd07,0x2dd7f177ffebfaffcc7,2,2,2,0x2dd7e063fffbfaffd08,2,0x2ddde066ffeefaffd09,0x2dfde06effeefaffd07,0x2dffe06effeefaffce7,
      0x2fffe06effeefaffce6,0x2fffe26effeefaffcc6,2,0x2dfde86effeefaffce7,2,2,2,0x2ddde066fffefaffd08,2,0x2dc065e2ffeafaffd89,0x2dc06fe2ffeafaffd49,0x2fc06fe2ffeafaffd48,
      0x2fc26fe2ffeafaffd28,2,0x2dc06feaffeafaffd48,0x2dc86feeffeafaffd08,0x2dcc6ffeffeafaffd06,0x2ddc7fffffeafaffca6,0x2ddd7fffffeafaffca5,2,2,2,0x2ddc6ffeffeefaffcc6,2,
      0x2ddc6ffefffefaffcc5,0x2ddc6ffefffffaffca5,0x2ddd6ffefffffaffca4,0x2ddf6ffffffffaffc64,2,0,2,0x2dc077e3ffeafbffd09,0x2fc077e3ffeafbffd08,0x2fc277e3ffeafbffce8,2,0x3dc077f3ffeafbffd07,
      0x3dd077f7ffeafbffcc7,2,2,0x3dd077f3ffeafbffce7,2,0x2dc177f3ffeafbffd07,0x2dd177f7ffeafbffcc7,2,2,2,0,0x2dc07de6ffeafeffd09,
      0x2dc07deeffeafeffd08,0x2dc87deeffeafeffce8,2,0x3dc07df6ffeafeffd07,0x3dd07df7ffeafeffcc7,0x3dd17df7ffeafeffcc6,2,2,0x3dd07df6ffeafeffce7,2,2,0,
      0x2ac0a0a2feeafaffe0a,0x2fc0e0e2feeafaffd8a,2,2,0x2fc5e0e2feeafaffd88,0x2fd7e0e3feebfaffd08,0x2ff7e0e3feebfaffd07,0x2fffe0e3feebfaffce7,0x2fffe0ebfeebfaffce6,0x2fffe8effeebfaffca6,2,0x2fffeceffeebfaffca5,
      2,2,2,2,0x2fdde0e6feeefaffd08,2,2,2,0x2fdde0e6fefefaffd07,0x2fdde0e6fefffaffce7,0x2fdde0e6fffffaffce6,0x2fdde0e6fffffbffcc6,
      0x2fdde1e6fffffbffcc5,2,0x2fc0e5e2feeafaffd88,0x2fc0f7e3feeafbffd08,0,2,2,0x2fc0f7e3ffeafbffd07,0x2fc0f7e3ffebfbffce7,2,0x2fc0fde6feeafeffd08,0x2fc0fdeefeeafeffd07,
      0x2fc8fdeefeeafeffce7,2,2,2,0,0x2bc2a2a2feeafaffdaa,2,0x2be3a2a2feeafaffda8,0x2bf3e2a3feebfaffd28,0x2bf7e2a3feebfaffd27,2,2,
      2,2,0x2bfba2a2feeafaffd68,2,2,0x2bc2a3a2feeafaffda9,0x2bc2b3e3feeafbffd29,0x2bc2b7e3feeafbffd28,2,2,0x2bc3b3f3feeafbffd27,0x2bd3b3f7feeafbffce7,
      2,2,0x2bd3f3f3feebfbffcc7,0x2bd7f3f3feebfbffcc6,2,2,2,0x2bc2b3e3ffeafbffd28,0x2bc2b3e3ffebfbffd08,0x2bc3b3e3fffbfbffd06,0x2bd3b3e3fffffbffcc6,0x2bd7b3e3fffffbffcc5,
      2,2,0x2bd3f3e3fffbfbffcc6,0x2bd7f3e3fffbfbffcc5,2,2,0x2acae0a2feeafaffdaa,0x2acfe0a2feeafaffda8,0x2bdfe0a3feebfaffd28,2,2,2,
      2,0x2edfe0a6feeefaffd28,2,2,2,0x2edfe0a6fefefaffd27,0x2edfe0a6fefffaffd07,0x2edfe0a6fffffaffd06,0x2fdfe0a6fffffbffcc6,0x2fdfe1a6fffffbffcc5,2,2,
      0x2aebe0a2feeafaffda8,0x2bfbe0a3feebfaffd28,2,2,2,2,0x2afbe0a2feeafaffd88,2,2,0x2ac0aae2feeafaffdaa,0x2ac0afe2feeafaffda8,0x2bc0bfe3feeafbffd28,
      2,2,2,0x2bc0bfe3ffeafbffd27,0x2bc0bfe3ffebfbffd07,2,0x2ec0bfe6feeafeffd28,2,2,2,0,0x2ac0abe2feeafaffda9,
      0x2bc0bbe3feeafbffd29,2,0x2bc1bbf3feeafbffd27,0x2bd1bbf7feeafbffce7,2,2,2,2,0x2bc0bbe3ffeafbffd28,0x2bc0bbe3ffebfbffd08,0x2bc1bbe3fffbfbffd06,0x2bd1bbe3fffffbffcc6,
      0x2bd5bbe3fffffbffcc5,2,2,0x2bd3fbe3fffbfbffca6,0x2bf3fbe3fffbfbffca5,0x2bfbfbe3fffbfbffc85,2,0x2bd7fbe3fffbfbffca5,2,2,0x2ac0aeeafeeafaffda8,0x2ec0beeefeeafeffd28,
      2,2,2,0,0x2ac8aeeefeeafaffd68,2,2
    ] = some [] := by decide +kernel

private theorem chunk_33 :
    checkFlat 20 21 true 0xa000808bfaabebff 18 14 5 [
      0x28082022feaefaffe0e,0x280c2022febefaffe0c,0x281c2022febffaffdcc,0x281d2022ffbffaffdca,0x291d2022fffffbffd6a,0x295d2022fffffbffd69,0x2ddd6062fffffbffce9,0x2fdde0e2fffffbffce6,0x2fdfe2e2fffffbffca6,2,0x2fdfe3e2fffffbffca5,2,
      0x2fdfe0e2fffffbffcc6,2,0x2fddeae2fffffbffca6,0x2fddebe2fffffbffca5,2,2,0x3ddd6462fffffbffce7,0x3ddd7462fffffbffcc7,0x3ddd7572fffffbffcc5,0x3ddd7773fffffbffc85,2,0,
      0x3ddd7577fffffbffc85,0x3ddd757ffffffbffc84,0x3ddd7d7ffffffbffc64,0x3ddd7dfffffffbffc63,0x3ddd7ffffffffbffc43,0x3fdd7ffffffffbffc42,0x3fdf7ffffffffbffc22,2,0,2,0x2ddde062fffffbffce8,0x2ddfe062fffffbffcc8,
      0x2fffe062fffffbffcc6,0,0x2fffe262fffffbffca6,0x2fffe3e2fffffbffca4,0x2ffff3e3fffffbffc64,2,0x2ffff3f3fffffbffc63,0x2ffff3f7fffffbffc43,2,0x2fffebe2fffffbffc84,2,0x2ddd65e2fffffbffce6,
      0x2ddd6fe2fffffbffca6,0x2fdd6fe2fffffbffca5,0x2fdf6fe2fffffbffc85,2,0x2ddd6feafffffbffca5,0x2ddd6feefffffbffc85,0x2ddd6ffefffffbffc84,2,2,2,0x291d2122fffffbffd69,0x291d3363fffffbffce9,
      0x2b1d33e3fffffbffce7,0x2b9d3be3fffffbffca7,0x2b9d3febfffffbffca5,2,0x2b9d3feffffffbffc85,2,0x2bddbbe3fffffbffca5,2,2,0x2b9f33e3fffffbffca7,0x2bdfb3e3fffffbffca5,2,
      2,0x2bbfb3e3fffffbffca5,0x2bbff3e3fffffbffc85,0x2bfff3e3fffffbffc84,0x2ffff3e3fffffbffc64,2,0,0x295d37e3fffffbffce6,0x29dd3fe3fffffbffca6,0x29dd3febfffffbffca5,0x29dd3feffffffbffc85,2,
      2,2,2,0x391d3773fffffbffce6,2,0x391d3777fffffbffcc6,0x391d377ffffffbffcc5,0x391d3f7ffffffbffca5,0x391d3ffffffffbffca4,0x399d3ffffffffbffc84,2,0x3d1d3773fffffbffcc6,
      0x3d5d3773fffffbffcc5,0x3ddd7773fffffbffc85,2,0x3dddf773fffffbffc84,0x3ddff773fffffbffc64,2,0x291d3373fffffbffce8,0x291d3377fffffbffcc8,0x291d377ffffffbffcc6,0x291d3f7ffffffbffca6,0x291d3ffffffffbffca5,0x299d3ffffffffbffc85,
      2,2,2,0x291f6023ffbffaffd4a,0x2b3fe023ffbffaffd47,0x2bbfe023ffbffaffd27,2,0,0x2bbfe223ffbffaffd07,2,2,0x295fe023ffbffaffd48,
      0x29dfe023ffbffaffd28,0x2bdfe0a3ffbffaffd26,0x2bdfe2a3ffbffaffd06,0x2bdfe3a3ffbffaffd05,0x2bdff3e3ffbffbffca5,0x2bdff7e3ffbffbffca4,2,2,0,0x2bdfeae3ffbffaffcc6,2,0x2bdfebe3ffbffaffcc5,
      0x2bdffbe3ffbffbffc85,2,0,2,0x2ddfe063fffffaffcc8,0x2fdfe0e3fffffaffcc6,0x2fdfe2e3fffffaffca6,0x2fdfe3e3fffffaffca5,2,2,0x3ddfe463fffffaffcc6,0x3ddff463fffffaffca6,
      2,2,2,0,2,0x291f6133ffbffaffd48,0x291f7137ffbffaffd08,0x291f753fffbffaffd06,0x291f7d3fffbffaffce6,0x291f7dbfffbffaffce5,0x299f7fffffbffaffc85,0x29df7fffffbffaffc84,
      2,2,2,2,0x391f7537ffbffaffd06,2,0x3d1f7537ffbffaffce6,0x3d5f7537ffbffaffce5,0x3ddf7577fffffaffc85,2,0x3ddf75f7fffffaffc84,2,
      0,0x291f7373ffbffbffcc8,0x2b1f73f3ffbffbffcc6,2,0x2b9f73f3ffbffbffca6,2,2,0x391f7773ffbffbffcc6,2,0x3d1f7773ffbffbffca6,0x3d5f7773ffbffbffca5,2,
      0,0x383d2032febffaffdc8,0x383f2032febffaffda8,2,0x393f6033febffaffd48,2,2,2,0x393f6133febffaffd47,0x393f7373febffbffcc7,2,2,
      0x393f7773febffbffcc6,2,0x393f7373ffbffbffcc6,0x393f7373fffffbffca6,0x397f7373fffffbffca5,2,0x3d3d3032febffaffd68,2,2,2,0x383d3037febffaffd68,2,
      0x383d3137febffaffd67,0x393d3377febffbffce7,2,2,2,0x393d3377ffbffbffce6,0x393d3377fffffbffcc6,0x397d3377fffffbffcc5,2,2,0x2c1c6026febefaffd8c,0x3c3d6036febefaffd88,
      0x3c3f6036febefaffd68,2,0x3d3f6037febffaffd08,2,2,0x3d3f6137febffaffd07,2,0x3d3f6037ffbffaffd07,0x3d3f6037fffffbffcc7,0x3d7f6037fffffbffcc6,2,0x3d3f6137fffffbffcc6,
      2,0x3d3d7036febefaffd48,2,2,0x3c3d7037febefaffd48,0x3c3d7137febefaffd47,0x3d3d7377febefbffcc7,2,2,2,0x3d3d7377ffbefbffcc6,2,
      2,0x2c5de026febefaffd89,0x2cdfe026febefaffd49,0x2effe026febefaffd47,0,0x2fffe226febefaffd07,2,2,0x2edfe0a6febefaffd47,0x2fdfe2a6febefaffd07,2,0x2fdfe3a6febefaffd06,
      2,0x2edfeae6febefaffce7,2,0x2edfebe6febefaffce6,2,2,0x2d5fe027febffaffd09,0x2f7fe027febffaffd07,0,0x2fffe227febffaffcc7,0x2fffe2a7febffaffcc6,2,
      2,2,0x2d5fe137febffaffd07,0x2d5ff137febffaffce7,2,2,0x2d5fe027ffbffaffd08,0x2d5fe027fffffbffcc8,0,0x2d5fe127fffffbffcc7,2,0x2ddde066fefefaffd09,
      0x2fdde0e6fefefaffd07,0x2fdfe2e6fefefaffcc7,2,0x2fdfe3e6fefefaffcc6,2,0x2fddeae6fefefaffcc7,0x2fddebe6fefefaffcc6,2,2,2,2,0x2ddde066fffefaffd08,
      0x2ddde066fffffbffcc8,0,0x2ddde166fffffbffcc7,2,0x3c5c6426febefaffd89,0x3d5c7426febefaffd49,2,0x3d5c7536febefaffd47,0x3d5c7777febefbffcc7,2,0x3d5c77f7febefbffcc6,2,
      0x3d5d7777febefbffcc6,2,0x3d5c7777ffbefbffcc6,2,0x3d5c7537febefaffd27,0x3d5d7537febefaffd26,0x3d5f7537febffaffce6,2,0x3d5f7537ffbffaffce5,2,0x3ddc6466fefefaffd09,2,
      2,0x3ddc65e6fefefaffd07,0x3ddc6fe6fefefaffcc7,0x3fdc6fe6fefefaffcc6,0x3fde6fe6fefefaffca6,2,2,2,0x3ddc6466fffefaffd08,0x3ddc6466fffffbffcc8,0x3ddd6466fffffbffcc7,2,
      0x3ddc6566fffffbffcc7,2,0x3c5c7c66febefeffd09,0x3c5c7ceefebefeffd07,0x3cdc7eeefebefeffcc7,2,2,0,0x3c5c7d76febefeffd07,2,0x3c5c7d77febefeffce7,0x3c5d7d77febefeffce6,
      2,0x3c5c7de6febefeffd07,0x3cdc7fe6febefeffcc7,0x3edc7fe6febefeffcc6,2,2,2,0,0x2c1c643efebefaffd89,0x2c1c6c3efebefaffd69,0x2c1c6cbefebefaffd68,0x2c9c6efefebefaffd08,
      0x2cdc6ffefebefaffd06,2,0x2ddc6ffefefefaffcc6,2,0x2ddc6ffefffefaffcc5,0x2ddc6ffefffffbffc85,0x2ddd6ffefffffbffc84,2,0,0x2e9c6ffefebefaffd06,2,0x2f9e6ffefebefaffcc6,
      2,2,2,0x2c1c743ffebefaffd49,0x2c1d753ffebefaffd47,0x2d1d777ffebefbffcc7,2,2,2,0x2d1d777fffbefbffcc6,2,0x2d1f753ffebffaffce7,
      2,2,0x2d1f753fffbffaffce6,0x2d1f753ffffffbffca6,0x2d5f753ffffffbffca5,2,0,0x3c1c753ffebefaffd47,0x3d1c777ffebefbffcc7,2,2,2,
      0x3d1c777fffbefbffcc6,2,0x3d1c753ffebefaffd27,2,0x2c1c7c7efebefeffd09,0x2c1c7cfefebefeffd08,0x2c9c7efefebefeffcc8,0x2e9c7ffefebefeffcc6,2,2,2,0x3c1c7d7efebefeffd07,
      2,0x3d1c7d7efebefeffce7,2,2,0,0x282ca02afeaefaffe0a,0x2c3ce02efeaefaffd8a,2,0x2c7de02efeaefaffd88,0x2d7fe02ffeaffaffd08,0x2f7fe02ffeaffaffd07,0x2fffe22ffeaffaffcc7,
      0x2fffe2affeaffaffcc6,2,2,2,2,2,0x2dfde06efeeefaffd08,2,2,2,0x2dfde06effeefaffd07,0x2dfde06effeffbffcc7,
      2,0x2dfde16effeffbffcc6,2,2,0x2c3ce43efeaefaffd88,0x2c3cf43ffeaefaffd48,2,2,0x2c3cfc7efeaefeffd08,0x2c3cfcfefeaefeffd07,0x2cbcfefefeaefeffcc7,2,
      2,2,2,0,0x283ea02afeaefaffdca,2,0x2a3fa02afeaefaffdc8,0x2b3fe02bfeaffaffd48,0x2b7fe02bfeaffaffd47,0x2fffe06bfeeffaffcc7,0x2fffe0ebfeeffaffcc6,2,
      2,2,0x2fffe06bffeffaffcc6,0x2fffe06bffeffbffca6,0x2fffe16bffeffbffca5,2,2,2,2,0x2bbfa22afeaefaffd68,2,2,
      2,0x28aee02afeaefaffdaa,0x28efe02afeaefaffda8,0x29ffe02bfeaffaffd28,2,2,2,2,0x2defe06afeeefaffd28,2,2,2,
      0x2defe06affeefaffd27,0x2defe06affeffbffce7,0x2defe06afffffbffce6,0x2dffe06afffffbffcc6,2,0x2defe16affeffbffce6,2,0x2aafe02afeaefaffda8,0x2bbfe02bfeaffaffd28,2,2,2,
      2,0x2bafe22afeaefaffd68,2,2,2,0x282ca82efeaefaffdca,0x282cac3efeaefaffdc8,0x283cbc3ffeaefaffd68,2,2,2,0x2c2cbc7efeaefeffd48,
      2,2,2,0,0x282cacaefeaefaffdc8,0x2c2cbceefeaefeffd48,2,2,2,0,0x28acaeeefeaefaffd68,2,
      2,2
    ] = some [] := by decide +kernel

private theorem chunk_34 :
    checkFlat 20 61 true 0xa000808bfaabebff 18 14 6 [
      0x2c882822feaafaffdce,0x3ccc2c22feaafaffdca,0x3ddc3c22feaafaffd6a,2,2,0x3ddc3d32feaafaffd68,0x3ddc3f73feaafbffce8,2,2,0x3ddd3f73feaafbffce7,2,0x3ddc3f73ffaafbffce7,
      2,0x3ddc3d37feaafaffd28,2,0x3ddd3d37feaafaffd27,0x3ddf7d37feabfaffcc7,2,2,2,0x3dcc6c62feeafaffd4a,2,0x3dcdec62feeafaffd48,0x3dcfec62feeafaffd28,
      2,2,0x3dcc6de2feeafaffd48,0x3dcc6fe2feeafaffd28,0x3fcc6fe2feeafaffd27,0x3fce6fe2feeafaffd07,2,2,0x3dcc6c62ffeafaffd49,0x3dcc6c62ffebfbffd09,0x3dcd6c62fffbfbffd07,0x3ddd6c62fffffbffcc7,
      0,2,2,0x3dcc6d62ffebfbffd08,2,0x3cdc6c26feaefaffd4a,2,0x3cddec26feaefaffd48,0x3cdfec26feaefaffd28,2,2,0x3cdc6c3efeaefaffd48,
      0,0x3cdc7c3ffeaefaffd08,2,0x3cdc7d3ffeaefaffd07,2,0x3cdc6c26febefaffd49,0x3cdc6c26febffaffd29,0x3cdd6c26ffbffaffd27,0x3ddd6c26fffffbffcc7,0,0x3ddd6d26fffffbffcc6,2,
      2,0x3ddf6c27ffbffaffcc7,2,2,2,0x3ccc3c66feaafeffd4a,0x3ccc3d76feaafeffd48,2,0x3cdc3d77feaafeffd08,0x3cdd3d77feaafeffd07,2,2,
      0x3ccc3de6feaafeffd48,0x3ccc3fe6feaafeffd28,0x3ecc3fe6feaafeffd27,0x3fce3fe6feaafeffce7,2,2,2,0x3ccc3c7efeaafeffd48,0,0x3cdc3c7ffeaafeffd08,2,2,
      0,0x2ec8a8a2feaafaffdca,0x2fc8e8e2feeafaffd4a,2,0x2fcde8e2feeafaffd48,2,0x2fdde8e6feeefaffce8,2,2,0x2fdde8e6fefefaffce7,0x2fdde8e6fefffaffcc7,0x2fdde8e6fffffaffcc6,
      0x2fdde8e6fffffbffca6,0x2fdde9e6fffffbffca5,2,0x2fc8ede2feeafaffd48,2,0x2fc8fde6feeafeffce8,2,2,0,0x2fc8e8e2ffeafaffd49,0x2fc8e8e2ffebfbffd09,0x2fc9e8e2fffbfbffd07,
      0x2fd9e8e2fffffbffcc7,0x2fdde8e2fffffbffcc6,0x2fdde8e6fffffbffca6,2,2,2,0x2fc8e9e2ffebfbffd08,2,0x2fcaaaa2feaafaffd6a,2,0x2febaaa2feaafaffd68,0x2ffbeaa3feabfaffce8,
      0x2fffeaa3feabfaffce7,2,2,2,2,0x2ffbaaa2feaafaffd48,2,0x2fcaaba2feaafaffd69,0x2fcabbe3feaafbffce9,0x2fcabfe3feaafbffce8,2,2,
      0x2fcbbbf3feaafbffce7,2,2,0x2fcabbe3ffaafbffce8,2,0x2ecae8a2feaafaffd8a,0x2ecfe8a2feaafaffd88,0x2fdfe8a3feabfaffd08,2,2,2,2,
      0x2edfe8a6feaefaffd28,2,2,0x2edfe8a6febefaffd27,0x2edfe8a6febffaffd07,0x2edfe8a6ffbffaffd06,0x2fdfe8a6fffffbffca6,0,0x2fdfe9a6fffffbffca5,2,2,0x2eebe8a2feaafaffd88,
      0x2ffbe8a3feabfaffd08,2,2,2,2,0x2efbe8a2feaafaffd68,2,0x2ec8aae2feaafaffd8a,0x2ec8afe2feaafaffd88,0x2fc8bfe3feaafbffd08,2,2,
      2,0x2fc8bfe3ffaafbffd07,0x2fc8bfe3ffebfbffcc7,0,2,0x2ec8bfe6feaafeffd28,2,2,0,0x2ec8abe2feaafaffd89,0x2fc8bbe3feaafbffd09,2,
      0x2fc9bbf3feaafbffd07,0x2fd9bbf7feaafbffcc7,2,2,2,2,0x2fc8bbe3ffaafbffd08,0x2fc8bbe3ffebfbffcc8,0,0x2fc9bbe3fffbfbffcc6,2,2,
      0x2caca82afeaafaffdca,0x2cbce82efeaefaffd4a,2,0x2cfde82efeaefaffd48,2,0x2dfde86efeeefaffce8,2,2,0x2dfde86effeefaffce7,2,0x2cbcec3efeaefaffd48,0x2cbcfc3ffeaefaffd08,
      2,2,0x2cbcfc7efeaefeffce8,2,2,0,0x2cbce82efebefaffd49,0x2cbce82efebffaffd29,0x2cbde82effbffaffd27,0x2dbde82efffffbffcc7,0x2dfde82efffffbffcc6,0x2dfde86efffffbffca6,
      2,0x2dbde92efffffbffcc6,2,2,0x2dbfe82fffbffaffcc7,0x2fbfe82fffbffaffcc6,0x2fbfea2fffbffaffca6,2,2,2,0x2cbea82afeaafaffd8a,2,
      0x2ebfa82afeaafaffd88,0x2fbfe82bfeabfaffd08,0x2fffe82bfeabfaffd07,0x2fffe86bfeebfaffcc7,2,0x2fffe86bffebfaffcc6,0x2fffe86bffebfbffca6,0x2fffe96bffebfbffca5,2,2,2,2,
      0x2fbfaa2afeaafaffd48,2,2,0x2caee82afeaafaffd8a,0x2cefe82afeaafaffd88,0x2dffe82bfeabfaffd08,2,2,2,2,0x2defe86afeeafaffd28,2,
      2,0x2defe86affeafaffd27,0x2defe86affebfbffce7,0x2defe86afffbfbffce6,0x2dffe86afffffbffca6,0,2,0x2defe96affebfbffce6,2,0x2eafe82afeaafaffd88,0x2fbfe82bfeabfaffd08,2,
      2,2,2,0x2fafea2afeaafaffd48,2,2,0x2caca82efeaafaffdaa,0x2cacac3efeaafaffda8,0x2cbcbc3ffeaafaffd48,2,2,2,
      0x2cacbc7efeaafeffd48,2,2,0,0x2c882caafeaafaffdcb,0x2c883ceefeaafeffd4b,0x3c883dfefeaafeffd48,2,0x3c983dfffeaafeffd08,0x3c993dfffeaafeffd07,2,2,
      0x3d983dfefeaafeffd08,2,2,0x2cc83deefeaafeffd49,2,0x2dc87deefeeafeffce9,2,2,0x2dc87deeffeafeffce8,2,0x2c8c3cfefeaafeffd49,0x2c9c3cfffeaafeffd09,
      0x2c9d3dfffeaafeffd07,2,2,2,0x2c9c7cfefeaefeffce9,2,2,0x2c9c7cfefebefeffce8,0x2c9c7cfefebffeffcc8,0x2c9d7cfeffbffeffcc6,2,2,
      0,0x2c882eeafeaafaffd8b,0x2cc82feafeaafaffd89,0x2dc83febfeaafbffd09,0x3dc83ffbfeaafbffd07,0x3dd83ffffeaafbffcc7,0x3ddc3ffffeaafbffcc6,2,2,0x3dd83ffbfeaafbffce7,2,0x2dc93ffbfeaafbffd07,
      0x2dd93ffffeaafbffcc7,0x2ddd3ffffeaafbffcc6,2,2,2,2,0x2dc83febffaafbffd08,0x2dc83febffebfbffcc8,0,0x2dc93febfffbfbffcc6,2,2,
      0x2dc86feafeeafaffd29,2,2,0x2dc86feaffeafaffd28,0x2dc86feaffebfbffce8,0x2dc96feafffbfbffce6,0x2dd96feafffffbffca6,0x2ddd6feafffffbffca5,0x2ddd6feefffffbffc85,0x2ddd6ffefffffbffc84,2,2,
      2,0,0x2e882feafeaafaffd89,0x2f883febfeaafbffd09,0x3f883ffbfeaafbffd07,0x3f983ffffeaafbffcc7,0x3f9c3ffffeaafbffcc6,2,2,0x3f983ffbfeaafbffce7,2,0x2f893ffbfeaafbffd07,
      0x2f993ffffeaafbffcc7,0x2f9d3ffffeaafbffcc6,2,2,2,2,0x2f883febffaafbffd08,0x2f883febffebfbffcc8,0x2fc83febffebfbffcc7,0x2fc87febffebfbffca7,2,0x2f893febfffbfbffcc6,
      2,2,0x2f8a2feafeaafaffd49,2,2,0x2c882caefeaafaffdab,0x2c8c2cbefeaafaffda9,0x2c9c3cbffeaafaffd49,0x2c9d3dbffeaafaffd47,0x2d9d3ffffeaafbffcc7,0x2f9d3ffffeaafbffcc6,0x2f9f3ffffeaafbffca6,
      2,0x2ddd3ffffeaafbffcc6,2,2,0x2d9d3fffffaafbffcc6,2,0x2d9f7dbffeabfaffcc7,2,2,2,2,0x3c9c3dbffeaafaffd47,
      0x3d9c3ffffeaafbffcc7,0x3f9c3ffffeaafbffcc6,0x3f9e3ffffeaafbffca6,2,0x3ddc3ffffeaafbffcc6,2,2,0x3d9c3fffffaafbffcc6,2,0x3d9c3dbffeaafaffd27,2,2,
      0x2c9c6cbefeaefaffd49,2,2,0x2c9c6cbefebefaffd48,0x2c9c6cbefebffaffd28,0x2c9d6cbeffbffaffd26,0x2d9d6cbefffffbffcc6,0x2ddd6cbefffffbffcc5,0x2ddd6cfefffffbffca5,0x2ddd6dfefffffbffca4,2,0x2d9d6dbefffffbffcc5,
      2,2,0x2d9f6cbfffbffaffcc6,2,2,0x2d9f6dbfffbffaffcc5,2
    ] = some [] := by decide +kernel

private theorem chunk_35 :
    checkFlat 20 26 true 0x8800808bee8bebff 18 15 5 [
      0x23002022fbe3fbffdcf,0x23402022ffe3fbffdcd,0x27402022ffe7ffffd6d,0x27442022ffffffffd6a,0x274c2022ffffffffd4a,2,0x27542022ffffffffd4a,2,0x275c6026ffffffffcea,2,2,0x275de026ffffffffce8,
      2,2,0x275c643effffffffce7,0x275c6c3effffffffcc7,2,2,2,0x27402422ffe7ffffd6c,0x27403c66ffe7ffffcec,0x2f403ceeffe7ffffce9,2,0x2f483ceeffe7ffffcc9,
      2,2,0x37403d76ffe7ffffce9,2,2,0x37503d76ffe7ffffcc9,2,0x27403de6ffe7ffffcea,2,2,0x27443c7effe7ffffce9,0x274c3c7effe7ffffcc9,
      2,2,2,0x3f442422ffe7ffffd69,0x3fcc2c22ffe7ffffd09,0x3fccaca2ffe7ffffd07,0x3fceeca2ffe7ffffcc7,0x3fcfeca2ffe7ffffcc6,2,2,0x3fccaee2ffe7ffffcc7,0x3fccafe2ffe7ffffcc6,
      2,0x3fccafe2ffe7ffffcc6,2,2,0x3fcc2caaffe7ffffd07,0x3fcc2eeaffe7ffffcc7,0x3fcc2feaffe7ffffcc6,2,0x3fcc2feaffe7ffffcc6,2,0x3fcc2caeffe7ffffce7,0x3fcc2cbeffe7ffffce6,
      2,0x3f543422ffe7ffffd29,2,0x3f543532ffe7ffffd27,0x3f543773ffe7ffffcc7,0x3f5437f3ffe7ffffcc6,2,0x3f5437f3ffe7ffffcc6,2,0x3f553773ffe7ffffcc6,2,0x3f543537ffe7ffffce7,
      0x3f54353fffe7ffffce6,0x3f5c3d3fffe7ffffca6,0x3f5c3dbfffe7ffffca5,2,2,0x3f553537ffe7ffffce6,0x3f577537ffe7ffffca6,2,0x3f57f537ffe7ffffca5,2,0x3f5c6426ffe7ffffce9,2,
      2,0x3f5de426ffe7ffffce7,2,2,0x3f5c643effe7ffffce7,0x3f5c6c3effe7ffffcc7,0x3f5c6cbeffe7ffffcc6,2,2,0x3f443c66ffe7ffffce9,0x3f443ceeffe7ffffce7,2,
      0x3f4c3ceeffe7ffffcc7,2,0x3f443d76ffe7ffffce7,2,2,0x3f443de6ffe7ffffce7,2,2,0x3f443c7effe7ffffce7,0x3f4c3c7effe7ffffcc7,2,2,
      0x27c06062ffe3fbffd4d,0x2fc0e0e2ffe3fbffd4a,0x2fc8e8e2ffe3fbffd0a,2,0x2fc8eceaffe3fbffd08,2,0x2fc8eceeffe3fbffce8,0x2fccecfeffe3fbffce6,2,0x2fdcecfeffe7fbffca6,2,2,
      0x2fcae0e2ffe3fbffd0a,0x2febe0e2ffe3fbffd08,0x2ffbe0e3ffe3fbffcc8,2,0x2ffbe1f3ffe3fbffcc6,2,2,0x2ffbe0e2ffe3fbffce8,2,2,0x2fc0eae2ffe3fbffd0a,0x2fc0ebe2ffe3fbffd09,
      0x2fc0fbe3ffe3fbffcc9,0x3fc0fff3ffe3fbffcc6,2,2,0x3fd0fff3ffe3fbffca6,2,0x2fc1fbf3ffe3fbffcc7,2,2,0x2fc0eeeaffe3fbffd08,2,0x2fc8eeeeffe3fbffcc8,
      0x2fcceefeffe3fbffcc6,2,2,2,0x3fc46462ffe3fbffd49,0x3fcc6c62ffe3fbffd09,2,0x3fcc6ceaffe3fbffd07,0x3fcc6eeaffe3fbffce7,0x3fcc6feaffe3fbffce6,0x3fcc7febffe3fbffca6,0x3fcc7ffbffe3fbffca5,
      2,2,0x3fcc6ceeffe3fbffce7,0x3fcc6cfeffe3fbffce6,2,0x3fd47462ffe3fbffd09,2,0x3fd47572ffe3fbffd07,0x3fd47773ffe3fbffcc7,0x3fd477f3ffe3fbffcc6,0x3fd47ff3ffe3fbffca6,0x3fd47ffbffe3fbffca5,
      2,0x3fd57773ffe3fbffcc6,0x3fd77773ffe3fbffca6,2,0x3fd47577ffe3fbffcc7,0x3fd4757fffe3fbffcc6,2,0x3fd57577ffe3fbffcc6,0x3fd77577ffe3fbffca6,2,2,2,
      0x27c5e062ffe3fbffd4a,0x27cfe062ffe3fbffd0a,0x27efe062ffe3fbffd09,0x27ffe062ffe3fbffce9,0x37ffe072fff3fbffce6,0x37fff072fff3fbffcc6,2,2,0x37ffe072fff7fbffcc6,2,2,0x27d7e063ffe3fbffcea,
      0x27f7e063ffe3fbffce9,0x27ffe063ffe3fbffcc9,0x2fffe06bffebfbffcc6,0x2fffe86bffebfbffca6,2,2,0x2fffe06bffeffbffca6,2,2,0x27d7e173ffe3fbffce8,2,2,
      2,0x27c065e2ffe3fbffd4a,0x27c06fe2ffe3fbffd0a,0,0x2fc06feaffe3fbffd08,0x2fc86feeffe3fbffcc8,0x2fcc6ffeffe3fbffcc6,2,2,2,0x2fc86feaffe3fbffce8,2,
      0x27c077e3ffe3fbffcea,0,0x37c077f3ffe3fbffce8,2,0x37d077f3ffe3fbffcc8,2,0x27c177f3ffe3fbffce8,2,2,2,0x23012022fbf3fbffdcd,0x23112022fbf7fbffd8d,
      0x23152022fffffbffd8a,0x231d2022fffffbffd6a,2,0x27152022ffffffffd4a,0x27152422ffffffffd49,0x27153c66ffffffffcc9,0x2f153ceeffffffffcc6,2,0x2f1d3ceeffffffffca6,2,2,0x37153d76ffffffffcc6,
      2,2,0,0x27553de6ffffffffcc6,2,2,2,0x27153c7effffffffcc7,0x271d3c7effffffffca7,2,0x27153c7fffffffffca7,0x27153d7fffffffffca6,
      0x27153f7fffffffffc86,0x27153fffffffffffc85,0x27953fffffffffffc65,2,2,0x271d6026fffffbffd0a,2,0x275de026fffffbffd08,0x27dfe026fffffbffcc8,2,0x2fdfe0a6fffffbffcc6,0x2fdfe8a6fffffbffca6,
      2,2,0x27dde066fffffbffcc8,0x2fdde0e6fffffbffcc6,0x2fdde8e6fffffbffca6,2,2,2,2,0x271d643efffffbffd07,0x271d6c3efffffbffce7,2,
      0x271d743ffffffbffcc7,0x271d753ffffffbffcc6,2,2,2,0x33352032fbf7fbffd89,0x333f2032fbf7fbffd49,2,0x333fa032fbf7fbffd48,0x33bfe032fbf7fbffd08,0x33ffe032fbf7fbffd07,0x37ffe072fbf7fbffcc7,
      2,2,2,0x373d6036fbf7fbffd09,2,0x377de036fbf7fbffd07,0x37ffe036fbf7fbffcc7,0,2,0x37fde076fbf7fbffcc7,2,2,
      2,0x373d643efbf7fbffd07,0x373d6c3efbf7fbffce7,2,2,0x37353032fbf7fbffd49,2,0x37353532fbf7fbffd47,0x37353d76fbf7ffffcc7,2,2,0x37353d7efbf7ffffcc6,
      0x373d3d7efbf7ffffca6,2,2,0x37353773fbf7fbffce7,0x373537f3fbf7fbffce6,0x37b53ff3fbf7fbffca6,2,2,2,0,0x33353037fbf7fbffd29,0x3335343ffbf7fbffd27,
      0x333d3c3ffbf7fbffce7,2,2,2,0x33353137fbf7fbffd28,0x33353377fbf7fbffce8,0x333533f7fbf7fbffce7,0x33b53bf7fbf7fbffca7,2,2,2,0x33353537fbf7fbffd27,
      2,0x33353777fbf7fbffce7,0x333537f7fbf7fbffce6,0x33b53ff7fbf7fbffca6,2,2,2,0x23136023fbf3fbffd4d,0x2333e023fbf3fbffd4b,0x23bbe023fbf3fbffd0b,0x2bbfe02bfbfbfbffd07,2,
      0x2fbfe82bfbfbfbffcc7,2,2,0x2bbfe82ffbfbfbffcc7,2,2,0x2bbfe02bfbfffbffce7,0x2bbfe02bfffffbffce6,0x2fbfe02bffffffffca6,0x2fbfe42bffffffffca5,2,2,
      0x2bfbe0a3fbf3fbffd08,0x2ffbe0e3fbf3fbffcc8,2,0x2ffbe5e3fbf3fbffcc6,2,2,0x2ffbe8a3fbf3fbffcc8,2,0x2ffbecabfbf3fbffcc6,2,0x2ffbecaffbf3fbffca6,2,
      2,0x233be023fbf3fbffd2b,0x2b3fe02bfbfbfbffd27,0x2f3fe02ffbfffbffcc7,2,2,0x2f3fe02ffffffbffcc6,0x2f3fe02fffffffffca6,0x2f3fe42fffffffffca5,2,0x2fbfe82bfbfbfbffcc7,2,
      2,2,0x2b3fe82ffbfbfbffce7,2,2,0x2b3fe02bfbfffbffd07,0x2b3fe02bfffffbffd06,0x2f3fe02bffffffffcc6,0x2f3fe42bffffffffcc5,2,2,0x2357e023fbf3fbffd4a,
      0x23dfe023fbf3fbffd0a,2,0x2bdfe0a3fbf3fbffd08,0x2fdfe8a3fbf3fbffcc8,2,0x2fdfecabfbf3fbffcc6,2,0x2fdfecaffbf3fbffca6,0x2fdfecbffbf3fbffca5,0x2fdffcbffbf3fbffc85,2,2,
      2,0x27d7e063fbf3fbffcea,0x2fd7e0e3fbf3fbffce8,2,2,2,0x27d7e5e3fbf3fbffce7,2,2,2,0x33376033fbf3fbffd49,0x333f6033fbf3fbffd29,
      2,2,0x37377033fbf3fbffd09,2,0x37377533fbf3fbffd07,2,0x37377773fbf3fbffcc7,0x373777f3fbf3fbffcc6,2,2,0x33377037fbf3fbffd09,0x3337743ffbf3fbffd07,
      0x333f7c3ffbf3fbffcc7,2,2,2,0x33377537fbf3fbffd07,2,0x33377777fbf3fbffcc7,0x333777f7fbf3fbffcc6,2,2,0x23136133fbf3fbffd4b,0x23137137fbf3fbffd0b,
      0x2317753ffbf3fbffd08,0x231f7d3ffbf3fbffcc8,0x2b1f7dbffbf3fbffcc6,2,2,2,2,2,0x33137537fbf3fbffd09,2,0x37137537fbf3fbffce9,2,
      0x23137373fbf3fbffceb,0x231373f3fbf3fbffcea,2,0x235377f3fbf3fbffce8,2,2,2,0x33137773fbf3fbffce9,2,0x37137773fbf3fbffcc9,2,0x23002122fbe3fbffdce,
      0x23003363fbe3fbffd4e,0x230033e3fbe3fbffd4d,0x23803be3fbe3fbffd0d,0x2b803febfbe3fbffd0a,2,0x2b883feffbe3fbffcca,0x2b8c3ffffbe3fbffcc8,0x2b9c3ffffbe3fbffca8,2,2,0x2bacbfeffbebfbffcc6,2,
      2,2,0x2bacbfeffbeffbffca6,2,0x2f883febfbe3fbffcca,0x3fcc3febffe3fbffcc6,0x3fdc3febffe3fbffca6,2,0x3fcc7febffe3fbffca6,2,2,2,
      0x2facbfebfbebfbffcc6,2,2,2,0x2facbfebfbeffbffca6,2,0x2bc0bbe3fbe3fbffd0a,0x2fc0fbe3fbe3fbffcca,0x3fc4ffe3ffe3fbffcc6,0x3fd4ffe3ffe3fbffca6,2,2,
      2,2,0x2fc5fbe3fbe3fbffcc8,2,2,0x2fc8bbe3fbe3fbffcca,0x3fccbfe3ffe3fbffcc6,0x3fdcbfe3ffe3fbffca6,2,2,2,2,
      0x2fecbbebfbebfbffcc6,2,2,0x2fecbbeffbebfbffca6,2,0x2fecbbebfbeffbffca6,2,2,0x234037e3fbe3fbffd4b,0x23c03fe3fbe3fbffd0b,0x2bc03febfbe3fbffd09,0x2bc83feffbe3fbffcc9,
      0x2bcc3ffffbe3fbffcc7,0x2bdc3ffffbe3fbffca7,2,2,2,0x2fc83febfbe3fbffcc9,0x3fcc3febffe3fbffcc6,0x3fdc3febffe3fbffca6,2,2,2,2,
      0x2bc0bfe3fbe3fbffd09,0x2fc8bfe3fbe3fbffcc9,0x3fccbfe3ffe3fbffcc6,0x3fdcbfe3ffe3fbffca6,2,2,2,2,2,2,0x27c077e3fbe3fbffceb,0x2fc0f7e3fbe3fbffce9,
      2,2,0x3fc477e3ffe3fbffce7,2,0x3fd477e3ffe3fbffcc7,2,2,2,0x27c5f7e3fbe3fbffce8,2,2,2,
      0x33003773fbe3fbffd4b,2,0x33103777fbe3fbffd0b,0x3314377ffbe3fbffd09,0x331c3f7ffbe3fbffcc9,0x3b1c3ffffbe3fbffcc7,0x3b9c3ffffbe3fbffca7,0x3bdcbffffbe3fbffca5,2,2,2,2,
      2,0x33353777fbf3fbffd07,0x333f3777fbf3fbffcc7,2,0x333fb777fbf3fbffcc6,2,2,0x33377777fbf3fbffcc7,0x3337f777fbf3fbffcc6,2,2,0x33353777fbf7fbffce7,
      2,0x37103773fbe3fbffd0b,0x3f543773ffe3fbffd07,2,0x3fd47773ffe3fbffcc7,2,2,2,0x3f543773ffe7ffffcc7,2,0,0x37353773fbf3fbffd07,
      0x373f3773fbf3fbffcc7,2,0x373fb773fbf3fbffcc6,2,2,0x37377773fbf3fbffcc7,0x3737f773fbf3fbffcc6,2,2,0x37353773fbf7fbffce7,2,0x23013373fbe3fbffd4c,
      0x23113377fbe3fbffd0c,0x2315377ffbe3fbffd09,0x231d3f7ffbe3fbffcc9,0x2b1d3ffffbe3fbffcc7,0x2b9d3ffffbe3fbffca7,0x2bddbffffbe3fbffca5,2,2,2,2,2,2,
      0x33353377fbf3fbffd08,0x333f3377fbf3fbffcc8,2,0x333fb377fbf3fbffcc7,2,2,0x37353377fbf3fbffce8,2,0x33353377fbf7fbffce8,0x33353377fffffbffce6,0x333d3377fffffbffcc6,2,
      0x37353377ffffffffca6,0x37353777ffffffffca5,0x37353f77ffffffffc85,2,2,0x23137373fbe3fbffcec,0x2333f373fbe3fbffcea,2,0x233bf373fbe3fbffcca,0x2b3ff37bfbebfbffcc6,2,2,
      2,0x2b3ff37bfbeffbffca6,2,0x2357f373fbe3fbffce9,2,2,2,0x33377373fbf3fbffce8,0x333f7373fbf3fbffcc8,2,2,0x37377373fbf3fbffcc8,
      2,0x33377373fbf7fbffcc8,0x33377373fffffbffcc6,0x333f7373fffffbffca6,2,2,0x33412122fbe3fbffdcb,0x37c16162fbe3fbffd4b,0x3fc1e1e2fbe3fbffd48,0x3fc9e9e2fbe3fbffd08,2,2,
      0x3fcbe1e2fbe3fbffd08,0x3febe1e2fbe3fbffd07,0x3ffbe1e2fbe3fbffce7,2,2,0x3fc1ebe2fbe3fbffd08,0,2,2,0x37c5e162fbe3fbffd49,0x37cfe162fbe3fbffd09,0x37efe162fbe3fbffd08,
      0x37ffe162fbe3fbffce8,0x37ffe172fbf3fbffce6,2,0x37ffe172fbf7fbffcc6,2,2,2,0x37c165e2fbe3fbffd49,0x37c16fe2fbe3fbffd09,0,0x3fc16feafbe3fbffd07,0x3fc96feefbe3fbffcc7,
      2,2,0x3fc96feafbe3fbffce7,2,2,0x37513122fbe3fbffd6b,2,2,0x37513532fbe3fbffd69,0x37513d76fbe3ffffce9,2,0x37513df6fbe3ffffce8,
      2,0x37553d7efbe3ffffce7,0x375d3d7efbe3ffffcc7,2,2,0x37513d76ffe3ffffce8,0x37513d76ffe7ffffcc8,2,0x37513537fbe3fbffd29,0x3755353ffbe3fbffd27,0x375d3d3ffbe3fbffce7,2,
      2,0x375d753ffbe7fbffcc7,2,0x375df53ffbe7fbffcc6,2,2,0,0x33536123fbe3fbffd4b,0x3373e123fbe3fbffd49,0x33fbe123fbe3fbffd09,2,0x3bfbe1a3fbe3fbffd07,
      0x3ffbe9a3fbe3fbffcc7,2,2,2,0x337be123fbe3fbffd29,2,0x3357e123fbe3fbffd49,0x33dfe123fbe3fbffd09,2,0x3bdfe1a3fbe3fbffd07,0x3fdfe9a3fbe3fbffcc7,2,
      2,2,2,2,0x33536133fbe3fbffd4a,0x33537137fbe3fbffd0a,0x3357753ffbe3fbffd07,0x335f7d3ffbe3fbffcc7,2,2,2,2,
      0x33537537fbe3fbffd09,2,0x33413363fbe3fbffd4b,0x334133e3fbe3fbffd4a,0x33c13be3fbe3fbffd0a,0x3bc13febfbe3fbffd07,2,0x3bc93feffbe3fbffcc7,2,2,0x3fc93febfbe3fbffcc7,2,
      2,0x3bc1bbe3fbe3fbffd08,0x3fc9bbe3fbe3fbffcc8,2,2,2,0x334137e3fbe3fbffd49,0x33c13fe3fbe3fbffd09,0x3bc13febfbe3fbffd07,0x3bc93feffbe3fbffcc7,2,2,
      0x3fc93febfbe3fbffcc7,2,2,0x3bc1bfe3fbe3fbffd07,0x3fc9bfe3fbe3fbffcc7,2,2,2,2,0x33413773fbe3fbffd49,2,0x33513777fbe3fbffd09,
      0x3355377ffbe3fbffd07,0x335d3f7ffbe3fbffcc7,2,2,2,2,0x33413373fbe3fbffd4a,0x33513377fbe3fbffd0a,0x3355377ffbe3fbffd07,0x335d3f7ffbe3fbffcc7,2,2,
      2,2,0x33753377fbf3fbffd07,0x337f3377fbf3fbffcc7,2,0x337fb377fbf3fbffcc6,2,2,0x33753377fbf7fbffce7,2
    ] = some [] := by decide +kernel

private theorem chunk_36 :
    checkFlat 20 25 true 0x8800808bee8bebff 18 15 5 [
      0x22802022fbe2faffe0f,0x22c02022ffe2faffe0d,0x26c02022ffe6feffdad,0x26c42022fffefeffdaa,0x26cc2022fffefeffd8a,2,0x26d42022fffffeffd6a,0x26d52022fffffeffd69,0x27d76023fffffeffce9,0x27f7e023fffffeffce7,0x27ffe023fffffeffcc7,0x2fffe02bfffffeffcc5,
      0x2fffe82bfffffeffca5,2,0x2fffe82ffffffeffc85,2,2,0x27ffe023fffffeffcc7,0x2fffe02bfffffeffcc5,0x2fffe82bfffffeffca5,2,0x2fffe82ffffffeffc85,2,2,
      0x27d7e023fffffeffce8,0x27dfe023fffffeffcc8,0x2fffe02bfffffeffcc5,0,0x2fffe82bfffffeffca5,2,0x2fffe82ffffffeffc85,2,2,0x37d76123fffffeffce7,0x37d77123fffffeffcc7,0x37d77533fffffeffcc5,
      2,0x37d77537fffffeffca5,0x37d7753ffffffeffca4,0x37df7d3ffffffeffc64,2,2,2,0x27d76133fffffeffce7,0x27d77137fffffeffca7,0x27d7753ffffffeffca5,2,2,
      0x37d77537fffffeffca5,2,0,2,2,0x26dc6026fffefeffd2a,2,2,0x26dde026fffefeffd28,0x26dfe026fffefeffd08,2,2,
      0x26dc643efffefeffd27,0x26dc6c3efffefeffd07,2,0x26dc743ffffefeffce7,2,2,0x26dc7c7efffefeffcc7,2,2,2,0x26c02422ffe6feffdac,0x26c03c66ffe6feffd2c,
      0x2ec03ceeffe6feffd29,0x2ec03eeeffe6feffd09,0x2ec03feeffe6feffd08,0x2fc03fefffe6ffffca8,0x2fc13fffffe6ffffca6,0x2fd13fffffe6ffffc86,2,2,0x3fc13fefffe6ffffca6,0x3fd13fefffe6ffffc86,2,2,
      0,0x2ec83ceeffe6feffd09,2,0x2ec83ceeffe6feffd09,2,0x36c03d76ffe6feffd29,2,0x36d03d77ffe6feffce9,0x36d13d77ffe6feffce8,2,2,0x37d03d76ffe6feffce9,
      0x37d13d76ffe6feffce8,2,2,0x26c03de6ffe6feffd2a,2,2,0x26c43c7effe6feffd29,0x26cc3c7effe6feffd09,2,0x26d43c7fffe6feffce9,0x26d53d7fffe6feffce7,2,
      2,2,0x26dc7c7effe6feffcc9,2,2,0x26ddfc7effe6feffcc7,0x26dffc7effe6feffca7,2,2,0x3ec42422ffe6feffda9,0x3ecc2c22ffe6feffd69,2,
      0x3ecc2caaffe6feffd67,0x3ecc2eeaffe6feffd27,0x3ecc2feaffe6feffd26,0x3fcc3febffe6ffffca6,0x3fcc3ffbffe6ffffca5,2,2,0x3fcd3febffe6ffffca5,2,0,0x3ecc2feaffe6feffd26,0x3fcc3febffe6ffffca6,
      0x3fcc3ffbffe6ffffca5,2,2,0x3fcd3febffe6ffffca5,2,0,0x3ecc2caeffe6feffd47,0x3ecc2cbeffe6feffd46,0x3edc3cbfffe6feffce6,2,0x3edc3dbfffe6feffce5,2,
      2,0x3fd43422ffe6feffd49,0x3fd53522ffe6feffd47,0x3fd77523ffe7feffcc7,2,0x3fd7f523ffe7feffcc6,0x3fdff523ffe7feffca6,2,0x3fd77533ffe7feffcc6,0x3fd77537ffe7feffca6,0x3fd7753fffe7feffca5,2,
      2,0x3fd53763ffe6ffffcc7,0x3fd537e3ffe6ffffcc6,0x3fd53fe3ffe6ffffca6,0x3fd53febffe6ffffca5,2,0x3fd537e3ffe6ffffcc6,0x3fd53fe3ffe6ffffca6,0x3fd53febffe6ffffca5,2,0x3fd53773ffe6ffffcc6,0x3fd53777ffe6ffffca6,
      0x3fd5377fffe6ffffca5,2,0,2,0x3fd43532ffe6feffd47,0x3fd43773ffe6ffffcc7,0x3fd437f3ffe6ffffcc6,0x3fd43ff3ffe6ffffca6,0x3fd43ffbffe6ffffca5,2,0x3fd437f3ffe6ffffcc6,0x3fd43ff3ffe6ffffca6,
      0x3fd43ffbffe6ffffca5,2,0x3fd53773ffe6ffffcc6,2,0,0x3fd43537ffe6feffd07,0x3fd4353fffe6feffd06,0x3fdc3d3fffe6feffcc6,0x3fdc3dbfffe6feffcc5,2,2,0x3fd53537ffe6feffd06,
      0x3fd77537ffe7feffca6,2,0x3fd7f537ffe7feffca5,0x3fdff537ffe7feffc85,2,2,0x3edc6426ffe6feffd29,2,2,0x3edde426ffe6feffd27,0x3edfe426ffe6feffd07,2,
      2,0x3edc643effe6feffd27,0x3edc6c3effe6feffd07,0x3edc6cbeffe6feffd06,0x3edc6efeffe6feffcc6,0x3edc6ffeffe6feffcc5,2,0x3edc6ffeffe6feffcc5,2,0x3edc743fffe6feffce7,2,0x3edc753fffe6feffce6,
      2,0x3ec43c66ffe6feffd29,0x3ec43ceeffe6feffd27,0x3ec43eeeffe6feffd07,0x3ec43feeffe6feffd06,0x3fc43fefffe6ffffca6,2,0x3fc53fefffe6ffffca5,2,0,0x3ecc3ceeffe6feffd07,2,
      0x3ec43d76ffe6feffd27,2,0x3ed43d77ffe6feffce7,0x3ed53d77ffe6feffce6,2,2,0x3ec43de6ffe6feffd27,2,2,0x3ec43c7effe6feffd27,0x3ecc3c7effe6feffd07,2,
      0x3ed43c7fffe6feffce7,2,2,0x27c06062ffe2faffd8d,0x37c16162ffe2faffd8a,0x37d17162ffe2faffd4a,2,0x37d17572ffe2faffd48,0x37d17d76ffe2feffce8,2,0x37d57d7effe2feffce6,0x37dd7d7effe2feffcc6,
      2,0x37dd7d7effe6feffca6,2,2,0,0x37d17577ffe2faffd08,0x37d5757fffe2faffd06,0x37dd7d7fffe2faffcc6,2,2,0x37dd757fffe6faffcc6,2,
      2,0,0x37d36163ffe3faffd0a,0x37f3e163ffe3faffd08,0x37fbe163ffe3faffce8,2,0x37fbe163ffe3faffce8,2,2,0x37d36173ffe3faffd09,0x37d37177ffe3faffcc9,0x37d7757fffe3faffcc6,
      2,2,2,0x37d37577ffe3faffcc8,2,0x37d36163fff3faffd09,0x37d36163fff7faffce9,0x37d76163fffffaffce7,0x37df6163fffffaffcc7,2,0x37df6167fffffaffca7,2,
      2,0x37c17363ffe2fbffd0a,0x37c173e3ffe2fbffd09,0x37c17be3ffe2fbffce9,0x3fc17febffe2fbffce6,0x3fc17fefffe2ffffca6,2,0,0x3fc97fefffe2fbffca6,2,2,0x3fc97febffe2fbffcc6,
      2,0x37c17773ffe2fbffd08,2,0x37d17777ffe2fbffcc8,0x37d5777fffe2fbffcc6,2,2,2,0x37c17373ffe2fbffd09,0x37d17377ffe2fbffcc9,0x37d5777fffe2fbffcc6,2,
      2,2,0x37f57377fff2fbffcc6,2,2,2,0,0x3fc46462ffe2faffd89,0x3fcc6c62ffe2faffd49,2,0x3fcc6ceaffe2faffd47,0x3fcc6eeaffe2faffd27,
      0x3fcc6feaffe2faffd26,0x3fcc7febffe2fbffcc6,0x3fcc7ffbffe2fbffcc5,0x3fdc7fffffe2fbffc85,0,2,2,0,0x3fcc6ceeffe2faffd27,0x3fcc6cfeffe2faffd26,0x3fdc7cffffe2faffcc6,2,
      0x3fdc7dffffe2faffcc5,2,2,0x3fd47462ffe2faffd49,2,0x3fd47572ffe2faffd47,0x3fd47773ffe2fbffce7,0x3fd477f3ffe2fbffce6,0x3fd47ff3ffe2fbffcc6,0x3fd47ffbffe2fbffcc5,0x3fdc7fffffe2fbffc85,0,
      2,0x3fd57773ffe2fbffce6,0x3fd77773ffe3fbffca6,2,0x3fd77773fff3fbffca5,0x3fd77773fff7fbffc85,0x3fd77773fffffbffc84,0x3fdf7773fffffbffc64,2,0,0x3fd47577ffe2faffd07,0x3fd4757fffe2faffd06,
      0x3fdc7d7fffe2faffcc6,0x3fdc7dffffe2faffcc5,2,2,0x3fd57577ffe2faffd06,0x3fd77577ffe3faffcc6,2,0x3fd77577fff3faffcc5,0x3fd77577fff7faffca5,0x3fd77577fffffaffca4,0x3fdf7577fffffaffc84,2,
      0x3fdc6466ffe6faffd09,2,2,0x3fdc647effe6faffd07,0x3fdc6c7effe6faffce7,0x3fdc6cfeffe6faffce6,0x3fdc6efeffe6faffcc6,0x3fdc6ffeffe6faffcc5,2,0x3fdc747fffe6faffcc7,2,0x3fdc757fffe6faffcc6,
      2,0x3fdc6466fffefaffd07,0,0x3fdc6466fffffaffce7,0x3fdd6466fffffaffce6,0x3fdf6467fffffaffca6,2,2,0x3fc47c66ffe2feffd09,0x3fc47ceeffe2feffd07,0x3fc47eeeffe2feffce7,0x3fc47feeffe2feffce6,
      0x3fc47fefffe2ffffca6,2,0,0x3fcc7ceeffe2feffce7,2,0x3fc47d76ffe2feffd07,2,0x3fd47d77ffe2feffcc7,0x3fd57d77ffe2feffcc6,2,2,0x3fc47c7effe2feffd07,
      0x3fcc7c7effe2feffce7,2,0x3fd47c7fffe2feffcc7,2,2,0,0x27c5e062ffe2faffd8a,0x27cfe062ffe2faffd4a,0x27efe062ffe2faffd49,0x27ffe062ffe2faffd29,0x37ffe072fff2faffd26,0x37fff072fff2faffd06,
      2,0x37fff077fff2faffcc6,2,0x37fff177fff2faffcc5,0x37fff377fff2fbffc85,0x37fff3f7fff2fbffc84,0x37fffbf7fff2fbffc64,2,0,2,0x37ffe072fff7faffce6,2,
      0,2,0x27d7e063ffe3faffd0a,0x27f7e063ffe3faffd09,0x27ffe063ffe3faffce9,0x2fffe06bffebfaffce6,0x2fffe86bffebfaffcc6,2,0x2fffe86fffebfaffca6,2,2,0x2fffe06bffeffaffcc6,
      2,2,0x27d7e173ffe3faffd08,0x27d7f177ffe3faffcc8,0x27d7f57fffe3faffcc6,2,2,0x37d7f577ffe3faffcc6,2,0,2,0x27d7e063fff3faffd09,
      0x27d7e063fff7faffce9,0x27d7e063fffffaffce8,0x27dfe063fffffaffcc8,0x2fffe06bfffffaffcc5,0,0x2fffe86bfffffaffca5,2,0x2fffe86ffffffaffc85,2,2,0x27dde066ffe6faffd0a,2,
      2,0x27dde47effe6faffd07,0x27ddec7effe6faffce7,2,0x27ddf47fffe6faffcc7,0x27ddf57fffe6faffcc6,2,2,2,0x27dde066fffefaffd08,0,2,
      0x27c065e2ffe2faffd8a,0x27c06fe2ffe2faffd4a,0,0x2fc06feaffe2faffd48,0x2fc86feeffe2faffd08,0x2fcc6ffeffe2faffd06,0x2fdc7fffffe2faffca6,0x2fdd7fffffe2faffca5,2,2,2,0x2fdc6ffeffe6faffcc6,
      2,2,2,0x2fc86feaffe2faffd28,2,0x27c077e3ffe2fbffd0a,0,0x37c077f3ffe2fbffd08,0x37d077f7ffe2fbffcc8,0x37d477ffffe2fbffcc6,2,2,
      2,0x37d077f3ffe2fbffce8,2,0x27c177f3ffe2fbffd08,0x27d177f7ffe2fbffcc8,0x27d577ffffe2fbffcc6,2,2,2,2,0,0x27c07de6ffe2feffd0a,
      0x2fc07deeffe2feffd08,0x2fc87deeffe2feffce8,2,0x2fc87deeffe2feffce8,2,0x37c07df6ffe2feffd08,0x37d07df7ffe2feffcc8,0x37d17df7ffe2feffcc7,2,2,0x37d07df6ffe2feffce8,2,
      0x27c47dfeffe2feffd07,0x27cc7dfeffe2feffce7,2,0x27d47dffffe2feffcc7,0x27d57dffffe2feffcc6,2,2,2,0,0x2ac0a0a2fbe2faffe0b,0x2fc0e0e2fbe2faffd8b,0x3fc1e1e2fbe2faffd88,
      0x3fd1f1e2fbe2faffd48,2,2,0x3fd3e1e3fbe3faffd08,0x3ff3e1e3fbe3faffd07,0x3ffbe1e3fbe3faffce7,2,2,0x3fd3e1f3fbe3faffd07,0x3fd3f1f7fbe3faffcc7,2,0x3fd3f5f7fbe3faffcc6,
      2,0x3fd3e1e3fbf3faffd07,0x3fd3e1e3fbf7faffce7,2,0x3fc1f3e3fbe2fbffd08,0,2,0x3fc1f3f3fbe2fbffd07,0x3fd1f3f7fbe2fbffcc7,2,2,0,
      2,0x2fc5e0e2fbe2faffd89,0x2fd7e0e3fbe3faffd09,0x2ff7e0e3fbe3faffd08,0x2fffe0e3fbe3faffce8,0x2fffe0ebfbebfaffce6,0x2fffe8effbebfaffca6,2,0x2fffeceffbebfaffca5,2,0x2fffe0ebfbeffaffcc6,2,
      2,0x2fd7e1f3fbe3faffd07,0x2fd7f1f7fbe3faffcc7,2,2,2,0x2fd7e0e3fbf3faffd08,0x2fd7e0e3fbf7faffce8,0x2fd7e0e3fffffaffce6,0x2fdfe0e3fffffaffcc6,2,0x2fd7e0e3fffffeffcc6,
      0x2fd7e4e3fffffeffcc5,2,0x2fdde0e6fbe6faffd09,2,2,2,2,0x2fc0e5e2fbe2faffd89,0x2fc0f7e3fbe2fbffd09,0,0x3fc0f7f3fbe2fbffd07,0x3fd0f7f7fbe2fbffcc7,
      2,2,0x3fd0f7f3fbe2fbffce7,2,0x2fc1f7f3fbe2fbffd07,0x2fd1f7f7fbe2fbffcc7,2,2,2,0,0x2fc0fde6fbe2feffd09,0x2fc0fdeefbe2feffd08,
      0x2fc8fdeefbe2feffce8,2,0x3fc0fdf6fbe2feffd07,0x3fd0fdf7fbe2feffcc7,0x3fd1fdf7fbe2feffcc6,2,2,0x3fd0fdf6fbe2feffce7,2,2,0x2fc0fde6ffe2feffd08,0x2fc0fde6ffe6feffce8,
      2,0x2ec8a8a2fbe2faffdab,2,2,0x2ec8acaafbe2faffda9,0x2ec8bceefbe2feffd29,2,0x2ec8bdeefbe2feffd28,2,0x2eccbcfefbe2feffd27,0x2edcbcfffbe2feffce7,2,
      2,0x2edcfcfefbe6feffcc7,2,0x2eddfcfefbe6feffcc6,2,2,0x2ec8bceeffe2feffd28,0x2ec8bceeffe6feffd08,2,0x2ec8acaefbe2faffd89,0x2eccacbefbe2faffd87,0x2edcbcbffbe2faffd27,
      2,2,2,0x2edcecbefbe6faffd27,2,0x2eddecbefbe6faffd26,0x2fdfecbffbe7faffca6,2,2,0x2fdfedbffbe7faffca5,2,2,
      2,0x2acae0a2fbe2faffdab,0x2acfe0a2fbe2faffda9,0x2bdfe0a3fbe3faffd29,2,0x3bdfe1a3fbe3faffd27,0x3fdff1a3fbe3faffce7,2,2,2,0x2bdfe1b3fbe3faffd27,0x2bdff1b7fbe3faffce7,
      2,2,2,0x2bdfe0a3fbf3faffd28,0x2bdfe0a3fbf7faffd08,0x2bdfe0a3fffffaffd06,0,0x2fdfe0a3fffffeffcc6,0x2fdfe4a3fffffeffcc5,2,2,0x2edfe0a6fbe6faffd29,
      2,2,2,2,0x2aebe0a2fbe2faffda9,0x2bfbe0a3fbe3faffd29,2,0x3bfbe1a3fbe3faffd27,0x3ffbf1a3fbe3faffce7,2,2,2,
      0x2bfbe1b3fbe3faffd27,0x2bfbf1b7fbe3faffce7,2,2,2,0x2bfbe0a3fbf3faffd28,0x2bfbe0a3fbf7faffd08,2,0x2afbe0a2fbe2faffd89,2,2,0x2ac0aae2fbe2faffdab,
      0x2ac0afe2fbe2faffda9,0x2bc0bfe3fbe2fbffd29,0x3bc0bff3fbe2fbffd27,0x3bd0bff7fbe2fbffce7,2,2,0x3fd0bff3fbe2fbffce7,2,2,0x2bc1bff3fbe2fbffd27,0x2bd1bff7fbe2fbffce7,2,
      2,2,0x3bc1bfe3fbe2fbffd27,0x3fd1bfe3fbe2fbffce7,2,2,2,0,0x2ec0bfe6fbe2feffd29,0x3ec0bff6fbe2feffd27,0x3ed0bff7fbe2feffce7,0x3ed1bff7fbe2feffce6,
      2,2,0x3fd0bff6fbe2feffce7,0x3fd1bff6fbe2feffce6,2,2,2,2,0x2ec0bfe6ffe2feffd28,0x2ec0bfe6ffe6feffd08,2,0x2ac0abe2fbe2faffdaa,
      0x2bc0bbe3fbe2fbffd2a,0x3bc0bff3fbe2fbffd27,0x3fc0bff7fbe2ffffcc7,2,2,0x3fc0bff7ffe2ffffcc6,0x3fc0bff7ffe6ffffca6,2,0x3bd0bff7fbe2fbffce7,2,2,0x3fd0bff3fbe2fbffce7,
      2,2,0x2bc1bbf3fbe2fbffd28,0x2bd1bbf7fbe2fbffce8,2,2,2,0x3bc1bbe3fbe2fbffd28,0x3fd1bbe3fbe2fbffce8,2,2,2,
      0,0x2ac0aeeafbe2faffda9,0x2ec0beeefbe2feffd29,2,0x2ec4befefbe2feffd27,0x2ed4befffbe2feffce7,2,2,2,2,0x2ec0beeeffe2feffd28,0x2ec0beeeffe6feffd08,
      2,0x2ac8aeeefbe2faffd69,0x2accaefefbe2faffd67,0x2adcbefffbe2faffd07,2,2,2,0x2edceefefbe6faffce7,2,0x2eddeefefbe6faffce6,2,2,
      2,2
    ] = some [] := by decide +kernel

private theorem chunk_37 :
    checkFlat 20 59 true 0x8800808bee8bebff 18 15 6 [
      0x23822222fba2faffdcf,0x33c32322fba2faffdcb,0x37c36362fbe2faffd4b,2,0x37c7e362fbe2faffd49,0x37cfe362fbe2faffd29,2,2,0x37c367e2fbe2faffd49,0x37c36fe2fbe2faffd29,0x3fc36feafbe2faffd27,0x3fcb6feefbe2faffce7,
      2,2,0x3fcb6feafbe2faffd07,2,2,0x37c36362ffe2faffd4a,0x37c36362ffe6feffd0a,0x37c76362fffefeffd07,0x37cf6362fffefeffce7,2,0x37d76362fffffeffcc7,0,
      2,2,0x37c36762ffe6feffd09,2,0x37d33322fba2faffd6b,2,2,0x37d33732fba2faffd69,0x37d33f76fba2feffce9,2,2,0x37d73f7efba2feffce7,
      0x37df3f7efba2feffcc7,2,2,0x37d33f76ffa2feffce8,2,0x37d33737fba2faffd29,0x37d7373ffba2faffd27,0x37df3f3ffba2faffce7,2,2,0x37df773ffba6faffcc7,2,
      2,2,0,0x33d36323fba3faffd4b,0x33d7e323fba3faffd49,0x33dfe323fba3faffd29,2,2,2,0x33d36333fba3faffd4a,0x33d37337fba3faffd0a,0x33d7773ffba3faffd07,
      0x33df7f3ffba3faffcc7,2,2,2,2,0x33d37737fba3faffd09,2,0x33d36323fbb3faffd4a,0x33d36323fbb7faffd2a,0x33d76323ffbffaffd27,0x33df6323ffbffaffd07,2,
      0x37d76323fffffeffcc7,0,0x37d76723fffffeffcc6,2,2,0x37df6327ffbffaffcc7,2,2,2,0x33c33363fba2fbffd4b,0x33c337e3fba2fbffd49,0x33c33fe3fba2fbffd29,
      0x3bc33febfba2fbffd27,0x3bcb3feffba2fbffce7,2,2,0x3fcb3febfba2fbffce7,2,2,2,0x33c33773fba2fbffd49,2,0x33d33777fba2fbffd09,0x33d7377ffba2fbffd07,
      0x33df3f7ffba2fbffcc7,2,2,2,2,0x33c33373fba2fbffd4a,0x33d33377fba2fbffd0a,0x33d7377ffba2fbffd07,0x33df3f7ffba2fbffcc7,2,2,2,
      2,0x33f73377fbb2fbffd07,0x33ff3377fbb2fbffce7,2,2,0x33f73377fbb7fbffcc7,2,0,0,0x2bc2a2a2fba2faffdcb,0x2fc2e2e2fbe2faffd4b,2,
      0x2fc7e2e2fbe2faffd49,0x2fd7e2e3fbe3faffce9,2,0x2fd7e3f3fbe3faffce7,2,2,0x2fd7e2e3fbf3faffce8,0x2fd7e2e3fbf7faffcc8,0x2fd7e2e3fffffaffcc6,0x2fdfe2e3fffffaffca6,2,0x2fd7e2e3fffffeffca6,
      0x2fd7e6e3fffffeffca5,2,2,0x2fc2e7e2fbe2faffd49,0x2fc2f7e3fbe2fbffce9,0x3fc2f7f3fbe2fbffce7,2,0x3fd2f7f3fbe2fbffcc7,2,0x2fc3f7f3fbe2fbffce7,2,2,
      0,2,0x2fc2e2e2ffe2faffd4a,0x2fc2e2e2ffe6feffd0a,0x2fc6e2e2fffefeffd07,0x2fcee2e2fffefeffce7,2,0x2fd6e2e2fffffeffcc7,0x2fd7e2e2fffffeffcc6,0x2fd7e2e3fffffeffca6,2,2,
      2,0x2fc2e6e2ffe6feffd09,2,0x2fcaaaa2fba2faffd6b,2,2,0x2fcaaeaafba2faffd69,0x2fcabeeefba2feffce9,2,0x2fcabfeefba2feffce8,2,0x2fcebefefba2feffce7,
      2,2,0x2fcabeeeffa2feffce8,2,0x2fcaaeaefba2faffd49,0x2fceaebefba2faffd47,0x2fdebebffba2faffce7,2,2,2,0x2fdeeebefba6faffce7,2,
      0x2fdfeebefba6faffce6,0x2fdfeebffba7faffca6,0x2fdfefbffba7faffca5,2,2,2,0x2bcae2a2fba2faffd8b,0x2bcfe2a2fba2faffd89,0x2bdfe2a3fba3faffd29,2,0x2bdfe3b3fba3faffd27,0x2bdff3b7fba3faffce7,
      2,2,0x2bdff3f3fba3fbffcc7,0x2bdff7f3fba3fbffcc6,2,2,0,0x2bdfe2a3fbb3faffd28,0x2bdfe2a3fbb7faffd08,0x2bdfe2a3ffbffaffd06,0,0x2fdfe2a3fffffeffca6,
      0,0x2fdfe6a3fffffeffca5,2,2,0x2fdfe2a6fba6faffd09,2,2,2,2,2,0x2bc2aae2fba2faffd8b,0x2bc2afe2fba2faffd89,
      0x2bc2bfe3fba2fbffd29,0x3bc2bff3fba2fbffd27,0x3bd2bff7fba2fbffce7,2,2,0x3fd2bff3fba2fbffce7,2,2,0x2bc3bff3fba2fbffd27,0x2bd3bff7fba2fbffce7,2,2,
      0x2bd3fff3fba3fbffcc7,0x2bd7fff3fba3fbffcc6,2,2,0x2bd3fff3fbb3fbffcc6,0x2bd3fff3fbb7fbffca6,2,0,0x2fc2bfe6fba2feffd09,0x3fc2bff6fba2feffd07,0x3fd2bff7fba2feffcc7,0x3fd3bff7fba2feffcc6,
      2,2,0x3fd2bff6fba2feffce7,2,2,2,0x2fc2bfe6ffa2feffd08,0x2fc2bfe6ffe6feffcc8,0,2,0x2bc2aeeafba2faffd89,0x2fc2beeefba2feffd09,
      2,0x2fc6befefba2feffd07,0x2fd6befffba2feffcc7,2,2,2,2,0x2fc2beeeffa2feffd08,0x2fc2beeeffe6feffcc8,0,2,0x2bcaaeeefba2faffd49,
      0x2bceaefefba2faffd47,0x2bdebefffba2faffce7,2,2,2,0x2fdeeefefba6faffcc7,2,0x2fdfeefefba6faffcc6,2,2,2,2,
      0x23a3a222fba2faffdcc,0x23b3e223fba3faffd4c,0x23f7e223fba3faffd4a,2,0x27f7e263fbe3faffcea,2,0x27f7e7e3fbe3faffce7,0x27f7efe3fbe3faffcc7,2,2,2,0x27f7e263ffe3faffce9,
      2,0x33b7e233fbb3faffd48,2,0x37b7f233fbb3faffd08,2,2,0x33b7f237fbb3faffd08,2,2,0x33b7e233fbb7faffd28,2,0x23b3e333fba3faffd4a,
      0x23b3f337fba3faffd0a,0x23b7f73ffba3faffd07,0x23bfff3ffba3faffcc7,2,2,2,2,0x33b3f737fba3faffd08,2,0x37b3f737fba3faffce8,2,0x23b3f373fba3fbffcea,
      0x23f3f7f3fba3fbffce7,0x23f3fff3fba3fbffcc7,2,2,2,0x33b3f773fba3fbffce8,2,0x37b3f773fba3fbffcc8,2,0,0x23b3e223fbb3faffd4b,0x23b3e223fbb7faffd2b,
      0x23b7e223ffbffaffd28,0x23bfe223ffbffaffd08,0x2bbfe22bffbffaffd06,0x2fbfea2bffbffaffcc6,2,2,0x2bbfea2fffbffaffcc6,2,2,0x27b7e223fffffeffcc8,0x27f7e223fffffeffcc7,0x27f7e263fffffeffca7,
      2,0x27b7e623fffffeffcc7,2,2,0x27bfe227ffbffaffcc8,0x2fbfe22fffbffaffcc6,0x2fbfea2fffbffaffca6,2,0x2fbfea2fffbffaffca6,2,2,2,
      0x23abe222fba2faffd8c,0x23efe222fba2faffd8a,0x27ffe226fba6faffd0a,0x37ffe236fbb6faffd07,0x37fff236fbb6faffce7,2,0x37fff237fbb6faffcc7,0x37fff337fbb6faffcc6,2,2,2,2,
      0x27ffe63efba6faffd07,0x27ffee3efba6faffce7,2,0x27fff63ffba6faffcc7,0x27fff73ffba6faffcc6,2,2,2,0x27ffe226ffbefaffd07,0,2,0x27ffe226fffefeffcc7,
      0,0x27ffe626fffefeffcc6,2,0x27efe262fbe2faffd2a,2,0x27efe7e2fbe2faffd27,0x27efefe2fbe2faffd07,2,0x27eff7e3fbe2fbffcc7,2,0x27eff7f3fbe2fbffcc6,2,
      0,2,0x27efe262ffe2faffd29,0x27efe262ffe6feffce9,0x27efe262fffefeffce7,0,0x27ffe262fffffeffca7,0,0x37ffe272fffffeffca5,0x37fff272fffffeffc85,2,2,
      0x27efe662ffe6feffce8,2,0x2bafe22afbaafaffd88,0x2fbfe22efbaefaffd08,2,2,2,2,0x2fafea2afbaafaffd48,2,2,0x2bafea2efbaafaffd48,
      2,2,0x2bafe22afbaefaffd68,2,0x23bba222fba2faffd8c,0x33bfa232fbb2faffd88,0x37bfe236fbb6faffd08,0x37ffe236fbb6faffd07,0x37ffe276fbf6faffcc7,2,0x37ffe276fff6faffcc6,0x37ffe276fff6feffca6,
      0x37ffe676fff6feffca5,2,2,2,2,0x37bfb232fbb2faffd48,2,2,0x33bfb237fbb2faffd28,2,0x33bfb337fbb2faffd27,0x33bfb377fbb2fbffce7,
      2,0,2,0x33bfa232fbb7faffd48,2,0,0x2bbfa22afbaafaffd88,0x2fbfe22efbaefaffd08,0x2fffe22efbaefaffd07,0x2fffe26efbeefaffcc7,2,0x2fffe26effeefaffcc6,
      0x2fffe26effeefeffca6,0x2fffe66effeefeffca5,2,2,2,2,0x2fbfaa2afbaafaffd48,2,2,0x2bbfaa2efbaafaffd48,2,2,
      0x2bbfa22afbaefaffd68,2,0x238223a2fba2faffdcd,0x238233e3fba2fbffd4d,0x23c237e3fba2fbffd4b,2,0x27c277e3fbe2fbffceb,0x3fc677e3ffe2fbffce7,2,0x3fd677e3ffe2fbffcc7,2,2,
      2,0x27c7f7e3fbe2fbffce8,0x27cff7e3fbe2fbffcc8,2,2,2,0x27c277e3ffe2fbffcea,2,0x338237f3fba2fbffd4a,2,0x339237f7fba2fbffd0a,0x339637fffba2fbffd08,
      0x339e3ffffba2fbffcc8,0x3b9e3ffffba2fbffcc7,0x3f9e3ffffba2fbffca7,0x3fde3fffffa2fbffca5,2,2,2,2,2,0x379237f3fba2fbffd0a,2,2,
      0x238333f3fba2fbffd4b,0x239333f7fba2fbffd0b,0x239737fffba2fbffd08,0x239f3ffffba2fbffcc8,0x2b9f3ffffba2fbffcc7,0x2f9f3ffffba2fbffca7,2,2,2,2,0x33b733f7fbb2fbffd07,0x33bf33f7fbb2fbffce7,
      2,2,0x37b733f7fbb2fbffce7,2,0x33b733f7fbb7fbffcc7,2,0,0x239373f3fba3fbffceb,0x23d7f3f3fba3fbffce8,0x23dff3f3fba3fbffcc8,2,2,
      2,0x33b773f3fbb3fbffce7,0x33bf73f3fbb3fbffcc7,2,2,0x37b773f3fbb3fbffcc7,2,0x33b773f3fbb7fbffcc7,2,0x239373f3fbb3fbffcea,0x239373f3fbb7fbffcca,0x239773f3ffbffbffcc7,
      0x239f73f3ffbffbffca7,2,2,2,0,0x23822be2fba2faffd8d,0x23c22fe2fba2faffd8b,0x27c23fe6fba2feffd0b,0x37c23ff6fba2feffd09,0x37d23ff7fba2feffcc9,0x37d33ff7fba2feffcc8,2,
      2,0x37d23ff6fba2feffce9,2,0x27c63ffefba2feffd08,0x27ce3ffefba2feffce8,2,0x27d63ffffba2feffcc8,0x27d73ffffba2feffcc7,2,2,2,0x3fc63fe6ffa2feffd07,
      0x3fce3fe6ffa2feffce7,2,0x3fd63fe6ffa2feffce7,2,2,0x3fc63fe6ffe6feffcc7,0,2,0x27c23fe6ffa2feffd0a,0x27c23fe6ffe6feffcca,0,0x27c63fe6fffefeffcc7,
      0x27ce3fe6fffefeffca7,2,2,2,0x27c26fe2fbe2faffd2b,0x3fc66fe2ffe2faffd27,0x3fce6fe2ffe2faffd07,2,0x3fd67fe2ffe2faffce7,2,0x3fd67ff2ffe2faffce6,0x3fd67ff7ffe2faffca6,
      0x3fd67fffffe2faffca5,0x3fde7fffffe2faffc85,2,0x3fd77ff7ffe2faffca5,0x3fd77ff7ffe3faffc85,0x3fd77ff7fff3faffc84,0x3fd77ff7fff7faffc64,0x3fd77ff7fffffaffc63,0x3fdf7ff7fffffaffc43,2,2,0x3fc66fe2ffe6feffce7,
      2,0,0x27c7efe2fbe2faffd28,0x27cfefe2fbe2faffd08,2,0x27d7efe3fbe3faffcc8,2,0x27d7eff3fbe3faffcc7,2,0x27d7efe3fbf3faffcc7,0x27d7efe3fbf7faffca7,0x27d7efe3fffffaffca5,
      0x27dfefe3fffffaffc85,2,2,2,0x27c26fe2ffe2faffd2a,0x27c26fe2ffe6feffcea,0x27c66fe2fffefeffce7,0x27ce6fe2fffefeffcc7,2,0x27d66fe2fffffeffca7,0x27d76fe2fffffeffca6,0x27d76fe3fffffeffc86,
      0x27d76ff3fffffeffc85,2,2,2,0,0x2b822feafba2faffd8a,0x2f823feefba2feffd0a,0x3f823ffefba2feffd08,0x3f923ffffba2feffcc8,0x3f933ffffba2feffcc7,2,2,
      0x3f923ffefba2feffce8,2,0x2f863ffefba2feffd08,0x2f963ffffba2feffcc8,0x2f973ffffba2feffcc7,2,2,2,2,0x2f823feeffa2feffd09,0x2f823feeffe6feffcc9,0x2fc23feeffe6feffcc8,
      0x2fc27feeffe6feffca8,0x2fc7ffeeffe6feffca5,0x2fcfffeeffe6feffc85,2,2,2,0x2f863feefffefeffcc6,0x2f8e3feefffefeffca6,2,2,2,0x2b8a2feefba2faffd4a,
      0x2b8e2ffefba2faffd48,0x2b9e3ffffba2faffce8,0x2b9f3ffffba2faffce7,0x2b9f7ffffba3faffca7,0x2bdffffffba3faffca5,0,2,0x2b9f7ffffbb3faffca6,0x2b9f7ffffbb7faffc86,0x2b9f7fffffbffaffc84,0,2,
      0x3b9e3ffffba2faffce7,0x3f9e3ffffba2faffcc7,0x3fde3fffffa2faffcc5,0x3fde7fffffe2faffc85,2,0,2,2,0x2f9e6ffefba6faffcc8,2,2,2,
      2,2,0x2f8a2feafba2faffd4a,2,2
    ] = some [] := by decide +kernel

private theorem chunk_38 :
    checkFlat 20 62 true 0xe880808be88bebff 18 14 6 [
      0x3f303022fa22faffdce,0x3f743422fe22faffdca,0x3ff47462fe62faffd4a,2,0x3ff5f462fe62faffd48,0x3ffff462fe62faffd08,0,2,0x3ff7f463fe63faffce8,0,2,2,
      0x3ff475e2fe62faffd48,0x3ff47fe2fe62faffd08,0,0x3ff47feafe62faffd07,0x3ffc7feefe62faffcc7,0x3ffc7ffefe62faffcc6,0x3ffc7ffffe62faffca6,0x3ffd7ffffe62faffca5,2,2,0x3ff477e3fe62fbffce8,0,
      2,0x3ff477e3ff62fbffce7,0x3ff477e3ff63fbffcc7,2,0x3ff47462ffe2faffd48,0,0x3ff47462ffe3fbffd08,2,0x3ff47562ffe3fbffd07,0x3ff47763ffe3fbffcc7,0x3ff477e3ffe3fbffcc6,0x3ff47fe3ffe3fbffca6,
      0x3ff47febffe3fbffca5,2,2,0x3f7c7426fe26faffd4a,2,0x3f7df426fe26faffd48,0x3ffff426fe26faffd08,0,2,0x3f7ff427fe27faffce8,0,2,
      2,0x3f7c743efe26faffd48,0x3f7c7c3efe26faffd28,0x3f7c7cbefe26faffd27,0x3ffc7efefe26faffcc7,0x3ffc7ffefe26faffcc6,2,0x3ffc7ffefe26faffcc6,2,2,0x3f7c743ffe26faffd28,2,
      0x3f7c7426fe3efaffd48,0,0x3f7c7426fe3ffaffd28,2,0x3f743c66fe22feffd4a,0x3f743ceefe22feffd48,0x3ff43eeefe22feffd08,0x3ff43feefe22feffd07,0x3ff43feffe22ffffcc7,2,0x3ff43fefff22ffffcc6,2,
      2,0x3f7c3ceefe22feffd28,2,0x3f743de6fe22feffd48,0x3ff43fe6fe22feffd08,0,2,0x3f743fe7fe22ffffce8,0,2,0x3f743fe7ff22ffffce7,2,
      0x3f743c7efe22feffd48,0x3f7c3c7efe22feffd28,2,0x3f743c7ffe22feffd28,2,0,0x3f743422fe66feffd6a,0x3f743422ffe6feffd68,0x3ff43422ffe6feffd48,2,0x3f743422ffe7ffffd28,2,
      0x3f743522ffe7ffffd27,0x3f743763ffe7ffffcc7,0x3f7437e3ffe7ffffcc6,2,0x3f7437e3ffe7ffffcc6,2,2,0x3f743422fe7efeffd68,0x3f7c3422fe7efeffd48,2,0x3f743422fe7ffeffd48,2,
      0,0x3f713122fb22faffdca,0x3ff17162fb62faffd4a,2,0x3ff5f162fb62faffd48,0x3ffff162fb62faffd08,0,2,0x3ffdf166fb66faffce8,2,2,2,
      0x3ff175e2fb62faffd48,0x3ff17fe2fb62faffd08,0,0x3ff17feafb62faffd07,0x3ff97feefb62faffcc7,2,2,0x3ff17de6fb62feffce8,0x3ff17deefb62feffce7,0x3ff97deefb62feffcc7,2,2,
      0x3ff17de6ff62feffce7,0x3ff17de6ff66feffcc7,2,0x3ff17162ffe2faffd48,0,0x3ff17162ffe6feffd08,2,0x3ff17562ffe6feffd07,0x3ff17d66ffe6feffcc7,2,2,0x3f737123fb23faffd4a,
      0x3f73f123fb23faffd49,0x3ffbf123fb23faffd09,2,0x3ffbf1a3fba3faffd07,2,0x3ffbf1a3fbe3faffce7,0x3ffbf1a3ffe3faffce6,0x3ffbf1a3ffe7feffca6,2,0x3ffbf5a3ffe7feffca5,2,0x3f77f123fb23faffd48,
      0x3ffff123fb23faffd08,2,2,0x3f7ff127fb27faffce8,2,2,2,0x3f737133fb23faffd49,0x3f737137fb23faffd29,2,0x3f737123fb33faffd49,0x3f737123fb37faffd29,
      2,0x3f713363fb22fbffd4a,0x3f7133e3fb22fbffd49,0x3ff13be3fb22fbffd09,0x3ff13febfb22fbffd07,0x3ff13feffb22ffffcc7,2,0x3ff13fefff22ffffcc6,2,0x3ff93feffb22fbffcc7,2,2,
      0x3ff1bbe3fba2fbffd07,2,0x3ff1bbe3fbe2fbffce7,0x3ff1bbe3ffe2fbffce6,0x3ff1bbe3ffe6ffffca6,2,0x3ff1bfe3ffe6ffffca5,0x3ff1bfe7ffe6ffffc85,2,0x3f7137e3fb22fbffd48,0x3ff13fe3fb22fbffd08,0x3ff13febfb22fbffd07,
      0x3ff93feffb22fbffcc7,2,2,2,0x3f713fe7fb22ffffce8,0x3f713feffb22ffffce7,0x3f793feffb22ffffcc7,2,2,0x3f713fe7ff22ffffce7,2,0x3f713373fb22fbffd49,
      0x3f713377fb22fbffd29,2,0,0x3f713122fb63fbffd6a,0x3f713122ffe3fbffd68,0x3ff13122ffe3fbffd48,2,0x3f713122ffe7ffffd28,2,0x3f713522ffe7ffffd27,0x3f713d66ffe7ffffcc7,2,
      0x3f713de6ffe7ffffcc6,2,2,0x3f713122fb73fbffd69,0x3f713122fb77fbffd49,2,0,0x3f353032fa32faffdca,0x3f3d7036fa36faffd4a,2,0x3f7df036fa36faffd48,0x3ffff036fa36faffd08,
      0,2,0x3ffdf076fa76faffce8,2,2,2,0x3f3d743efa36faffd48,0x3f3d7c3efa36faffd28,0x3f3d7cbefa36faffd27,0x3fbd7efefa36faffcc7,2,0x3fbd7ffefa36faffcc6,
      2,2,0x3f3d7c7efa36feffce8,0x3f3d7cfefa36feffce7,2,2,0x3f3d7c7efe36feffce7,0x3f3d7c7efe76feffcc7,2,0x3f3d7036fe3efaffd48,0,0x3f3d7036fe7efeffd08,
      2,0x3f3d7436fe7efeffd07,0x3f3d7c76fe7efeffcc7,2,2,0x3f377033fa33faffd4a,0x3f37f033fa33faffd49,0x3fbff033fa33faffd09,0x3fbff03bfa3bfaffd07,0x3fbff83ffa3bfaffcc7,0x3fbffc3ffa3bfaffcc6,2,
      2,0x3fbff03bfa3ffaffce7,0x3fbff03bfe3ffaffce6,0x3fbff03bfe7ffeffca6,2,0x3fbff43bfe7ffeffca5,2,2,0x3f77f033fa33faffd48,0x3ffff033fa33faffd08,2,2,
      0x3ff7f073fa73faffce8,2,2,2,0x3f377133fa33faffd49,0x3f377373fa33fbffce9,0x3f3773f3fa33fbffce8,2,2,0x3f377373fb33fbffce8,0x3f377373fb73fbffcc8,2,
      0x3f377033fb33faffd49,0x3f377033fb73fbffd09,2,0x3f377133fb73fbffd08,0x3f377373fb73fbffcc8,0x3f3773f3fb73fbffcc7,2,2,0x3f353037fa32faffd8a,0x3f35343ffa32faffd88,0x3f3d3c3ffa32faffd48,0x3f3d3cbffa32faffd47,
      0x3fbd3efffa32faffce7,2,0x3fbd3ffffa32faffce6,0x3fbd3ffffa32fbffcc6,0x3fbd3ffffb32fbffcc5,0x3fbd3ffffb73fbffc85,2,0,2,2,0x3f353c7ffa32feffd28,0x3f353cfffa32feffd27,
      0x3fb53efffa32feffce7,0x3fb53ffffa32feffce6,0x3fb53ffffa32ffffcc6,0x3fb53ffffb32ffffcc5,0x3fb53ffffb73ffffc85,2,0,2,2,0x3f353c7ffe32feffd27,0x3f353c7ffe76feffce7,2,
      0x3f353c7ffe7efeffce6,0x3f3d3c7ffe7efeffcc6,0x3f3dbc7ffe7efeffcc5,2,0x3f353137fa32faffd89,0x3f353377fa32fbffd29,0x3f3533f7fa32fbffd28,0x3fb53bf7fa32fbffce8,0x3fb53ffffa32fbffce6,0x3fb53ffffa32ffffcc6,0x3fb53ffffe32ffffcc5,0x3fb53ffffe76ffffc85,
      2,0x3fb53ffffe7effffc84,0x3fbd3ffffe7effffc64,0x3fbdbffffe7effffc63,2,0x3fbd3ffffa32fbffcc6,2,2,2,0x3f353377fb32fbffd28,0x3f353377fb73fbffce8,2,
      0,0x3f353032fa37faffd8a,0x3f353032fe3ffaffd88,0x3f3d3032fe3ffaffd68,2,0x3f353032fe7ffeffd48,2,0x3f353432fe7ffeffd47,0x3f353c76fe7ffeffce7,2,2,0x3f353c7efe7ffeffce6,
      0x3f3d3c7efe7ffeffcc6,0x3f3dbc7efe7ffeffcc5,2,0x3f353032fb37faffd89,0x3f353032fb77fbffd49,2,0x3f353132fb77fbffd48,0x3f353373fb77fbffce8,0x3f3533f3fb77fbffce7,0x3fb53bf3fb77fbffca7,0x3fb53ffbfb77fbffca5,2,
      2,2,2,0,0x3f303532fa22faffdcb,0x3f303d76fa22feffd4b,0x3f303dfefa22feffd49,0x3fb03ffefa22feffd09,0,2,0x3f383dfefa22feffd29,2,
      0x3f703df6fa22feffd49,0x3ff03ff6fa22feffd09,0,0x3ff0bff6faa2feffd07,2,0x3ff0bff6fae2feffce7,2,0x3ff07df6fa62feffce9,0x3ff0fdf6fae2feffce7,2,0,2,
      2,0x3f343d7efa22feffd49,0x3f3c3d7efa22feffd29,0x3f3cbd7efa2afeffd27,0x3fbefd7efa2afeffcc7,2,0x3fbffd7efa2afeffcc6,2,2,0x3f3cbd7efa2efeffd07,2,0x3f3c7d7efa26feffce9,
      0x3f3cfd7efa2efeffce7,2,0,2,2,0x3f303d76fe22feffd4a,0x3f303d76fe66feffd0a,0x3f703d76ffe6feffd07,0x3ff03d76ffe6feffce7,2,0x3f703d76ffe7ffffcc7,2,
      0,0x3ff07d76ffe6feffcc7,2,2,0x3f343d76fe7efeffd07,0x3f3c3d76fe7efeffce7,2,0x3f343d76fe7ffeffce7,2,0x3f3c7d76fe7efeffcc7,2,2,
      0x3f303773fa22fbffd4b,0x3f3037f3fa22fbffd4a,0x3fb03ff3fa22fbffd0a,0x3fb03ffbfa22fbffd09,0x3fb83ffffa22fbffcc9,0x3fbc3ffffa22fbffcc8,2,0x3fbcbffffa2afbffcc6,2,2,0x3fbcbffffa2efbffca6,2,
      0x3ff0bff3faa2fbffd07,0x3ff0fff3fae2fbffcc7,2,2,2,0x3ff0bff3fae2fbffce7,2,0x3f7037f3fa22fbffd49,0x3ff03ff3fa22fbffd09,0x3ff03ffbfa22fbffd08,0x3ff83ffffa22fbffcc8,0x3ffc3ffffa22fbffcc7,
      2,2,0x3ff0bff3faa2fbffd07,2,0x3ff0bff3fae2fbffce7,2,0x3ff077f3fa62fbffce9,0x3ff0f7f3fae2fbffce7,2,0,2,2,
      0x3f313773fa22fbffd4a,0x3f337773fa23fbffcea,0x3f33f773fa23fbffce9,2,0x3f77f773fa23fbffce7,2,2,2,0x3f337773fb33fbffce8,0x3f337773fb37fbffcc8,2,0x3f337773fb73fbffcc8,
      2,0x3f303773fb22fbffd4a,0x3f303773fb63fbffd0a,0x3f703773ffe3fbffd07,0x3ff03773ffe3fbffce7,2,0x3f703773ffe7ffffcc7,2,0,0x3ff07773ffe3fbffcc7,2,2,
      0x3f313773fb73fbffd08,0x3f313773fb77fbffce8,2,0x3f337773fb73fbffcc8,0x3f33f773fb73fbffcc7,2,2,0x3f303537fa22faffd8b,0x3f34353ffa22faffd89,0x3f3c3d3ffa22faffd49,0x3f3c3dbffa22faffd48,0x3fbc3ffffa22faffce8,
      0x3ffc3ffffa22faffce7,0x3ffc7ffffa62faffca7,0x3ffdfffffa62faffca5,2,2,2,0,2,0x3f3cbd3ffa2afaffd47,0x3fbefd3ffa2afaffce7,2,0x3fbffd3ffa2afaffce6,
      0x3fbffd3ffa2bfaffcc6,2,2,0x3f3cbd3ffa2efaffd27,2,0x3f3c753ffa26faffd29,0x3f3cf53ffa2efaffd27,0x3fbef53ffa2efaffce7,0x3fbff53ffa2efaffce6,0x3fbff53ffa2ffaffcc6,2,2,
      0,2,2,0x3f313537fa22faffd8a,0x3f337537fa23faffd2a,0x3f33f537fa23faffd29,0x3fbbf537fa23faffce9,0x3fbff53ffa2bfaffce6,0x3fbff53ffa2ffaffcc6,2,0x3fbffd3ffa2bfaffcc6,0x3fbffdbffa2bfaffcc5,
      0x3fbffffffa2bfaffc85,0x3ffffffffa2bfaffc84,0x3ffffffffa6bfaffc64,2,0,0x3fbff53ffa2ffaffcc6,2,0x3ffbf5b7faa3faffce6,0x3ffbf5f7fae3faffca6,0,2,2,
      0x3ffbf5b7fae3faffcc6,2,0x3f77f537fa23faffd27,0x3ffff537fa23faffce7,2,2,0x3f7ff537fa27faffce7,2,2,0x3ff7f577fa63faffcc7,2,0x3ff7f5f7fa63faffcc6,
      2,2,0x3f337537fb33faffd28,0x3f337537fb37faffd08,2,0x3f337537fb73fbffce8,2,0
    ] = some [] := by decide +kernel

private theorem chunk_39 :
    checkFlat 20 61 true 0xe880808be88bebff 18 14 6 [
      0x3ea82822fa22faffdce,0x3eec2c22fe22faffdca,0x3fec6c62fe62faffd4a,2,0x3fedec62fe62faffd48,2,2,0x3fec6de2fe62faffd48,2,2,0x3fec6c62ffe2faffd48,0,
      0x3fec6c62ffe3fbffd08,2,0x3fec6d62ffe3fbffd07,2,0x3efc6c26fe26faffd4a,2,0x3efdec26fe26faffd48,2,2,0x3efc6c3efe26faffd48,0,0x3efc7c3ffe26faffd08,
      2,0x3efc7d3ffe26faffd07,2,0x3efc6c26fe3efaffd48,0,0x3efc6c26fe3ffaffd28,2,0x3eec3c66fe22feffd4a,0x3eec3d76fe22feffd48,2,0x3efc3d77fe22feffd08,0x3efd3d77fe22feffd07,
      2,2,0x3eec3de6fe22feffd48,2,2,0x3eec3c7efe22feffd48,0,0x3efc3c7ffe22feffd08,2,2,0,0x3eec2c22fe66feffd6a,
      0x3eec2c22ffe6feffd68,0,0x3fec2c22ffe7ffffd08,2,0x3fec2d22ffe7ffffd07,2,2,0x3eec2c22fe7efeffd68,0,0x3efc2c22fe7ffeffd28,2,2,
      0,0x3ee8a8a2faa2faffdca,0x3fe8e8e2fae2faffd4a,2,0x3fede8e2fae2faffd48,2,0x3ffde8e6fae6faffce8,2,2,2,0x3fe8ede2fae2faffd48,2,
      0x3fe8fde6fae2feffce8,0x3fe8fdf6fae2feffce7,2,2,0x3fe8fde6fee2feffce7,0x3fe8fde6fee6feffcc7,2,0x3fe8e8e2ffe2faffd48,0x3fe8e8e2ffe3fbffd08,2,0x3fe8e9e2ffe3fbffd07,2,
      0x3fe8e8e2ffe6feffd08,2,0x3fe8ece2ffe6feffd07,0x3fe8fce6ffe6feffcc7,2,2,0x3eeae8a2faa2faffd8a,0x3eefe8a2faa2faffd88,0x3fffe8a3faa3faffd08,2,2,2,
      2,0x3effe8a6faa6faffd28,2,2,2,0x3eebe8a2faa2faffd89,0x3ffbe8a3faa3faffd09,2,0x3ffbe9a3fba3faffd07,2,0x3ffbe9a3fbe3fbffcc7,0x3ffbe9a3ffe3fbffcc6,
      2,0,0x3ffbe9b3faa3faffd07,0x3ffbf9b7faa3faffcc7,2,0x3ffbfdb7faa3faffcc6,2,2,0x3ffbe8a3fbb3faffd07,0x3ffbe8a3fbb7faffce7,2,0x3ffbe8a3fbf3fbffcc7,
      0x3ffbe8a3fff3fbffcc6,2,0x3ffbe9a3fbf3fbffcc6,2,0x3ee8aae2faa2faffd8a,0x3ee8afe2faa2faffd88,0x3fe8bfe3faa2fbffd08,0x3fe8bff3faa2fbffd07,0x3ff8bff7faa2fbffcc7,2,2,2,
      2,0x3fe8bfe3fba2fbffd07,0x3fe8bfe3fbe3fbffcc7,0x3fe8bfe3ffe3fbffcc6,2,2,0x3ee8bfe6faa2feffd28,0x3ee8bff6faa2feffd27,0x3ef8bff7faa2feffce7,0x3ef9bff7faa2feffce6,2,2,
      2,0x3ee8bfe6fea2feffd27,0x3ee8bfe6fee6feffce7,0x3ee8bfe6ffe6feffce6,2,2,0x3ee8abe2faa2faffd89,0x3fe8bbe3faa2fbffd09,0x3fe8bff3faa2fbffd07,0x3fe8bff7faa2ffffcc7,2,0x3fe8bff7fea2ffffcc6,
      2,0x3ff8bff7faa2fbffcc7,2,2,0x3fe9bbf3faa2fbffd07,0x3ff9bbf7faa2fbffcc7,2,2,2,0x3fe9bbe3fba2fbffd07,2,0x3fe9bbe3fbe3fbffcc7,
      0x3fe9bbe3ffe3fbffcc6,2,0x3fe9bbe3fbf3fbffcc6,2,0x3fe8bbe3fba2fbffd08,0x3fe8bbe3fbe3fbffcc8,0x3fe8bbe3ffe3fbffcc7,2,0x3fe9bbe3fbf3fbffcc6,2,2,0x3ee8a8a2fae2faffdaa,
      0x3ee8a8a2ffe2faffda8,0x3fe8a8a2ffe3fbffd48,2,0x3fe8a9a2ffe3fbffd47,0x3fe8bbe3ffe3fbffcc7,0,0x3fe8bfe3ffe3fbffcc6,2,2,2,2,0x3ee8a8a2ffe6feffd68,
      2,0x3ee8aca2ffe6feffd67,0x3ee8bce6ffe6feffd07,2,0x3ee8bde6ffe6feffd06,2,2,0x3eaca82afa2afaffdca,0x3ebce82efa2efaffd4a,2,0x3efde82efa2efaffd48,2,
      0x3ffde86efa6efaffce8,2,2,2,0x3ebcec3efa2efaffd48,0x3ebcfc3ffa2efaffd08,2,0x3ebcfd3ffa2efaffd07,2,0x3ebcfc7efa2efeffce8,0x3ebcfd7efa2efeffce7,2,
      2,0x3ebcfc7efe2efeffce7,0x3ebcfc7efe6efeffcc7,2,0x3ebce82efe3efaffd48,0x3ebce82efe3ffaffd28,2,0x3ebce82efe7efeffd08,2,0x3ebcec2efe7efeffd07,0x3ebcfc6efe7efeffcc7,2,
      2,0x3eaee82afa2afaffd8a,0x3eefe82afa2afaffd88,0x3fffe82bfa2bfaffd08,2,2,2,2,0x3fefe86afa6afaffd28,2,2,2,
      0x3eafe82afa2afaffd89,0x3fbfe82bfa2bfaffd09,0x3fbfe83bfa3bfaffd07,0x3fbff83ffa3bfaffcc7,0x3fbffc3ffa3bfaffcc6,2,2,0x3fbfe83bfa3ffaffce7,0x3fbfe83bfe3ffaffce6,0x3fbfe83bfe7ffeffca6,2,0x3fbfec3bfe7ffeffca5,
      2,2,0x3fbfe93bfa2bfaffd07,0x3fbff93ffa2bfaffcc7,0x3fbffd3ffa2bfaffcc6,2,0x3fbffd3ffa2bfaffcc6,2,2,0x3fbfe82bfb3bfaffd07,0x3fbfe82bfb3ffaffce7,0x3fbfe82bff3ffaffce6,
      0x3fbfe82bff7ffeffca6,2,0x3fbfec2bff7ffeffca5,2,0x3fbfe82bfb7bfbffcc7,2,0x3fbfe92bfb7bfbffcc6,2,0x3eaca82efa2afaffdaa,0x3eacac3efa2afaffda8,0x3ebcbc3ffa2afaffd48,2,
      0x3ebcbd3ffa2afaffd47,0x3fbcbf7ffa2afbffcc7,2,2,2,0x3fbcbf7ffb2afbffcc6,2,2,0x3eacbc7efa2afeffd48,0x3eacbd7efa2afeffd47,0x3facbf7ffa2affffcc7,2,
      0x3fadbf7ffa2affffcc6,2,2,0x3facbf7ffb2affffcc6,2,2,0x3eacbc7efe2afeffd47,0x3eacbc7efe6efeffd07,2,0x3eacbc7efe7efeffd06,0x3ebcbc7efe7ffeffcc6,2,
      0x3ebdbc7efe7ffeffcc5,2,0x3eaca82afa2efaffdaa,0x3eaca82afe3efaffda8,0x3ebca82afe3ffaffd68,2,2,0x3eaca82afe7efeffd68,2,0x3eacac2afe7efeffd67,0x3eacbc6efe7efeffd07,2,
      2,0x3eacbc7efe7efeffd06,0x3ebcbc7ffe7efeffcc6,2,0x3ebdbc7ffe7efeffcc5,2,0x3ea82caafa22faffdcb,0x3ea83ceefa22feffd4b,0x3ea83dfefa22feffd49,2,0x3eb83dfffa22feffd09,0x3eb93dfffa22feffd08,
      2,2,0x3ee83deefa22feffd49,2,0x3fe87deefa62feffce9,0x3fe97deefb62feffce7,2,2,2,2,0x3eac3cfefa22feffd49,0x3ebc3cfffa22feffd09,
      0x3ebd3dfffa22feffd07,2,2,0x3ebd3cfffa32feffd07,2,0x3ebd3cfffa37feffcc7,2,0x3ebd3cfffb37feffcc6,2,0x3ebc7cfefa26feffce9,0x3ebd7cfefa36feffce7,2,
      0x3ebd7cfefa37feffcc7,0x3ebd7cfefb37feffcc6,2,2,2,0x3ea83ceefe22feffd4a,0x3ea83ceefe66feffd0a,0x3ee83ceeffe6feffd07,0,2,0x3fe87ceeffe6feffcc7,2,
      2,0x3eac3ceefe7efeffd07,0,0x3ebc3ceefe7ffeffcc7,2,2,0x3ebc7ceefe7efeffcc7,2,2,0x3ea82eeafa22faffd8b,0x3ee82feafa22faffd89,0x3fe83febfa22fbffd09,
      0x3fe83ffbfa22fbffd08,0x3ff83ffffa22fbffcc8,0x3ffc3ffffa22fbffcc7,2,2,0x3fe93ffbfa22fbffd07,0x3ff93ffffa22fbffcc7,0x3ffd3ffffa22fbffcc6,2,2,2,0x3fe93febfb22fbffd07,
      2,0x3fe93febfb63fbffcc7,2,0x3fe93febfb73fbffcc6,2,0x3fe83febfb22fbffd08,0x3fe83febfb63fbffcc8,0x3fe83febffe3fbffcc6,0,2,0x3fe93febfb73fbffcc6,2,
      2,0x3fe86feafa62faffd29,0x3fe96feafb62faffd27,2,0x3fe96feafb63fbffce7,0x3fe96feafb73fbffce6,0x3ff96feafb77fbffca6,2,2,0,2,2,
      0x3ea82feafa22faffd8a,0x3fa83febfa22fbffd0a,0x3fa83ffbfa22fbffd09,0x3fb83ffffa22fbffcc9,0x3fbc3ffffa22fbffcc8,2,0x3fbd3ffffa32fbffcc6,2,2,2,0x3fa93ffbfa22fbffd08,0x3fb93ffffa22fbffcc8,
      0x3fbd3ffffa22fbffcc7,2,0x3fbd3ffffa32fbffcc6,2,2,2,0x3fe93febfb22fbffd07,0x3fe97febfb62fbffcc7,2,2,2,0x3fe93febfb63fbffcc7,
      2,0x3fe93febfb73fbffcc6,2,0x3fa83febfb22fbffd09,0x3fa83febfb63fbffcc9,0x3fe83febffe3fbffcc6,0,2,0x3fe87febffe3fbffca6,2,0x3fa93febfb73fbffcc7,2,
      2,0x3ea82caefa22faffdab,0x3eac2cbefa22faffda9,0x3ebc3cbffa22faffd49,0x3ebd3dbffa22faffd47,0x3fbd3ffffa22fbffcc7,0,0x3ffd3ffffa22fbffcc6,2,2,0x3fbd3ffffb22fbffcc6,2,
      0x3fbf7dbffa23faffcc7,2,2,2,2,0x3ebc3dbffa22faffd48,0x3fbc3ffffa22fbffcc8,0,0x3ffc3ffffa22fbffcc7,2,2,0x3fbc3ffffb22fbffcc7,
      2,0x3ebd3cbffa32faffd47,0x3fbf7cbffa33faffcc7,2,2,2,0x3fbf7cbffb33faffcc6,2,0x3ebd3cbffa37faffd07,2,0x3ebd3cbffb37faffd06,0x3fbd3cbffb77fbffca6,
      2,0x3fbd3dbffb77fbffca5,2,2,0x3ebc6cbefa26faffd49,0x3ebd6cbefa36faffd47,0x3fbf6cbffa37faffcc7,2,2,0x3fbf6dbffa37faffcc6,2,0x3fbf6cbffb37faffcc6,
      2,0x3ebd6cbefa37faffd27,0x3ebd6cbefb37faffd26,0x3fbd6cbefb77fbffcc6,2,0x3fbd6dbefb77fbffcc5,2,2,2,2
    ] = some [] := by decide +kernel

private theorem chunk_40 :
    checkFlat 20 59 true 0xe880808be88bebff 18 14 6 [
      0x3ba22222fa22faffdce,0x3be32322fb22faffdca,0x3fe36362fb62faffd4a,2,0x3fe7e362fb62faffd48,0x3fefe362fb62faffd28,2,2,0x3fe367e2fb62faffd48,0x3fe36fe2fb62faffd28,0x3fe36feafb62faffd27,0x3feb6feefb62faffce7,
      2,2,2,0x3fe36362ffe2faffd48,0,0x3fe36362ffe6feffd08,2,0x3fe36762ffe6feffd07,2,0x3bf36323fb23faffd4a,0x3bf7e323fb23faffd48,0x3bffe323fb23faffd28,
      2,2,2,0x3bf36333fb23faffd49,0x3bf37337fb23faffd09,2,0x3bf37737fb23faffd08,2,0x3bf36323fb33faffd49,0x3bf36323fb37faffd29,2,0x3be33363fb22fbffd4a,
      0x3be337e3fb22fbffd48,0x3be33fe3fb22fbffd28,0x3be33febfb22fbffd27,0x3beb3feffb22fbffce7,2,2,2,0x3be33773fb22fbffd48,2,0x3bf33777fb22fbffd08,2,2,
      0x3be33373fb22fbffd49,0x3bf33377fb22fbffd09,2,0x3bf73377fb32fbffd07,2,0x3bf73377fb37fbffcc7,2,0,0,0x3be32322fb63fbffd6a,0x3be32322ffe3fbffd68,0,
      0x3fe32322ffe7ffffd08,2,0x3fe32722ffe7ffffd07,2,2,0x3be32322fb73fbffd69,0x3bf32322fb77fbffd29,2,0x3bf72332fb77fbffd27,2,0x3bf73337fb77fbffcc7,2,
      0,0x3bf73737fb77fbffcc6,2,0,0x3be2a2a2faa2faffdca,0x3fe2e2e2fae2faffd4a,2,0x3fe7e2e2fae2faffd48,0x3ff7e2e3fae3faffce8,2,2,2,
      2,0x3fe2e7e2fae2faffd48,0x3fe2f7e3fae2fbffce8,0x3fe2f7f3fae2fbffce7,2,2,0x3fe2f7e3fbe2fbffce7,0x3fe2f7e3fbe3fbffcc7,2,2,0x3fe2e2e2ffe2faffd48,0x3fe2e2e2ffe3fbffd08,
      2,0x3fe2e3e2ffe3fbffd07,0x3fe2f3e3ffe3fbffcc7,2,2,0x3fe2e2e2ffe6feffd08,2,0x3fe2e6e2ffe6feffd07,2,0x3beae2a2faa2faffd8a,0x3befe2a2faa2faffd88,0x3bffe2a3faa3faffd28,
      2,2,2,0x3fffe2a6faa6faffd08,2,2,2,2,2,0x3be2aae2faa2faffd8a,0x3be2afe2faa2faffd88,0x3be2bfe3faa2fbffd28,
      0x3be2bff3faa2fbffd27,0x3bf2bff7faa2fbffce7,2,2,2,0x3be2bfe3fba2fbffd27,0x3be2bfe3fbe3fbffce7,0x3be2bfe3ffe3fbffce6,2,2,0x3fe2bfe6faa2feffd08,0x3fe2bff6faa2feffd07,
      0x3ff2bff7faa2feffcc7,0x3ff3bff7faa2feffcc6,2,2,2,2,0x3fe2bfe6fea2feffd07,0x3fe2bfe6fee6feffcc7,0x3fe2bfe6ffe6feffcc6,2,2,0x3be2aeeafaa2faffd88,
      0x3fe2beeefaa2feffd08,2,2,2,0x3fe2beeefea2feffd07,0x3fe2beeefee6feffcc7,0x3fe2beeeffe6feffcc6,2,2,0x3beaaeeefaa2faffd48,2,2,
      0x3be2a2a2fae2faffdaa,0x3be2a2a2ffe2faffda8,0x3be2a2a2ffe3fbffd68,2,0x3be2a3a2ffe3fbffd67,0x3be2b3e3ffe3fbffd07,0x3be2b7e3ffe3fbffd06,2,2,2,0x3fe2a2a2ffe6feffd48,2,
      0x3fe2a6a2ffe6feffd47,0x3fe2bee6ffe6feffcc7,0x3fe2beeeffe6feffcc6,0x3feabeeeffe6feffca6,2,2,0x3fe2bfe6ffe6feffcc6,2,2,2,0x3ba3a222fa22faffdcc,0x3bb3e223fa23faffd4c,
      0x3bf7e223fa23faffd4a,2,0x3ff7e263fa63faffcea,0x3ff7e663fe63faffce8,2,2,0x3ff7e7e3fa63faffce7,0x3ff7efe3fa63faffcc7,0x3ff7efebfa63faffcc6,2,2,2,
      0x3ff7e263ffe3faffce7,0,0x3ff7e263ffe3fbffcc7,0x3ff7e363ffe3fbffcc6,0x3ff7f363ffe3fbffca6,2,2,0x3bb7e233fa33faffd49,2,0x3bb7f237fa33faffd09,0x3bb7f63ffa33faffd07,0x3bbffe3ffa33faffcc7,
      0x3bbffebffa33faffcc6,0x3bbffefffa33faffca6,2,0x3bbffe3ffa3bfaffcc6,0x3bbffe3ffa3ffaffca6,0x3bbffe3ffe3ffaffca5,2,2,0x3bb7f737fa33faffd07,2,0x3bb7f777fa33fbffcc7,2,
      0x3bb7f777fb33fbffcc6,0x3bb7f777fb73fbffca6,2,0x3bb7e233fa37faffd29,0x3bb7e233fe3ffaffd27,0x3bbfe233fe3ffaffd07,0x3bbfe23bfe3ffaffd06,0x3bbfea3ffe3ffaffcc6,0x3bbfee3ffe3ffaffcc5,2,2,0x3fb7e233fe7ffeffcc7,
      2,0x3fb7e633fe7ffeffcc6,2,2,0x3bb3e333fa23faffd4a,0x3bb3f337fa23faffd0a,0x3bb7f73ffa23faffd07,0x3bbfff3ffa23faffcc7,0x3bbfffbffa23faffcc6,0x3bbffffffa23faffca6,0x3bfffffffa23faffca5,2,
      0x3bbfff3ffa2bfaffcc6,0x3bbfff3ffa2ffaffca6,2,2,2,0x3bb3f737fa23faffd09,2,0x3bb3f373fa23fbffcea,0x3bf3f7f3fa23fbffce7,0x3bf3fff3fa23fbffcc7,0x3bf3fffbfa23fbffcc6,2,
      2,2,0x3bb3f773fa23fbffce9,2,0x3bb3f373fb23fbffce9,0x3bb3f373fb63fbffcc9,0x3bf3f373ffe3fbffcc6,0,2,0x3ff3f373ffe3fbffca6,2,0x3bb3e223fb33faffd4a,
      0x3bb3e223fb37faffd2a,0x3bb7e223ff3ffaffd27,0x3bbfe223ff3ffaffd07,0x3bbfe22bff3ffaffd06,0x3bbfea2fff3ffaffcc6,2,2,0x3fb7e223ff7ffeffcc7,2,0x3fb7e623ff7ffeffcc6,2,2,
      0x3fbfe227ff3ffaffcc7,0x3fbfe22fff3ffaffcc6,0x3fbfea2fff3ffaffca6,2,2,2,0x3bb3e223fb73fbffd0a,0x3bf3e223fff3fbffd07,0,2,0x3ff3e263fff3fbffcc7,2,
      2,0x3bb3e323fb73fbffd09,0x3bb3f363fb73fbffcc9,0x3bf3f7e3fb73fbffcc6,0x3bf3ffe3fb73fbffca6,0x3bf3ffebfb73fbffca5,2,2,0x3ff3f7e3fb73fbffca6,2,0x3bb3f773fb73fbffcc7,2,
      0x3bb3f777fb73fbffca7,0x3bb7f77ffb73fbffca5,2,2,0x3babe222fa22faffd8c,0x3befe222fa22faffd8a,0x3fffe226fa26faffd0a,0x3fffe236fa36faffd08,0x3ffff237fa36faffcc8,0x3ffff337fa36faffcc7,2,0x3ffff737fa36faffcc6,
      2,2,0x3fffe236fa37faffce8,0x3fffe236fb37faffce7,0x3fffe236fb77fbffca7,0x3fffe236fff7fbffca5,0,0x3fffe236fff7ffffc85,0x3fffe636fff7ffffc84,2,0x3fffe336fb77fbffca6,2,
      0x3fffe626fe26faffd08,2,0x3fffe626fe66feffcc8,0x3fffe626ffe6feffcc6,0,2,0,0x3fffe63efa26faffd07,0x3fffee3efa26faffce7,0x3fffeebefa26faffce6,0x3fffeefefa26faffcc6,0x3fffeffefa26faffcc5,
      2,0x3ffff63ffa26faffcc7,0x3ffff73ffa26faffcc6,2,0x3ffff73ffa26faffcc6,2,2,0x3fffe226fe3efaffd07,0,0x3fffe226fe3ffaffce7,0x3fffe226ff3ffaffce6,0x3fffe226ff7ffbffca6,
      2,0x3fffe326ff7ffbffca5,2,0x3fffe226fe7efeffcc7,2,0x3fffe626fe7efeffcc6,2,0x3fefe262fa62faffd2a,0x3fefe662fe62faffd28,2,0x3fefe662fe66feffce8,0x3fefe662fe7efeffce6,
      0,0x3fffe662fe7ffeffca6,0x3fffe662ff7ffeffca5,0x3fffe662ff7fffffc85,0x3fffe762ff7fffffc84,2,0x3fffe672fe7ffeffca5,2,0,0x3fefe7e2fa62faffd27,0x3fefefe2fa62faffd07,0x3fefefeafa62faffd06,
      0x3fefefeefa62faffce6,0x3fefeffefa62faffce5,0x3ffffffffa62faffc85,0,0,0x3ffffffffa72faffc84,2,0x3feff7e3fa62fbffcc7,0x3feff7f3fa62fbffcc6,2,0x3feff7f3fa62fbffcc6,2,
      0x3feff7e3fb62fbffcc6,0x3feff7e3fb63fbffca6,0x3feff7e3fb73fbffca5,2,2,0x3fefe262ffe2faffd27,0,0x3fefe262ffe3fbffce7,0x3fefe262fff3fbffce6,0x3fffe262fff7fbffca6,2,0x3fffe272fff7fbffca5,
      2,0x3fefe362ffe3fbffce6,0x3feff363ffe3fbffca6,2,0x3feff373ffe3fbffca5,2,0x3fefe262ffe6feffce7,2,0x3fefe662ffe6feffce6,2,0x3bafe22afa2afaffd89,0x3fbfe22efa2efaffd09,
      0x3fbfe23efa3efaffd07,0x3fbff23ffa3efaffcc7,0x3fbff33ffa3efaffcc6,2,2,0x3fbfe23efa3ffaffce7,0x3fbfe23efb3ffaffce6,0x3fbfe23efb7ffbffca6,2,0x3fbfe33efb7ffbffca5,2,2,
      0x3fbfe63efa2efaffd07,0x3fbff63ffa2efaffcc7,0x3fbff73ffa2efaffcc6,2,0x3fbff73ffa2efaffcc6,2,2,0x3fbfe22efe3efaffd07,0x3fbfe22efe3ffaffce7,0x3fbfe22eff3ffaffce6,0x3fbfe22eff7ffbffca6,2,
      0x3fbfe32eff7ffbffca5,2,0x3fbfe22efe7efeffcc7,2,0x3fbfe62efe7efeffcc6,2,0x3bafea2efa2afaffd49,0x3bafee3efa2afaffd47,0x3bbffe3ffa2afaffce7,0x3bbfff3ffa2afaffce6,0x3bbfff7ffa2afbffca6,2,
      0x3bbfff7ffb2afbffca5,2,0x3bbfff3ffa2afaffce6,0x3bbfff7ffa2afbffca6,2,0x3bbfff7ffb2afbffca5,2,0x3bbffe3ffa3afaffce6,0x3bbffe3ffa3ffaffca6,0x3bbffe3ffe3ffaffca5,2,0x3bbffe3ffb3ffaffca5,
      2,0x3faffe7efa2afeffcc7,0x3fafff7efa2afeffcc6,2,2,2,0x3faffe7efe2afeffcc6,2,0x3bafeeaefa2afaffd47,0x3faffeeefa2afeffcc7,2,2,
      2,0x3faffeeefe2afeffcc6,2,0x3bafeeeefa2afaffd27,2,0x3bafe22afa2efaffd69,0x3bafe22afe3efaffd67,0x3bbfe22afe3ffaffd27,0x3bbfe22aff3ffaffd26,0x3bbfe22aff7ffbffce6,2,0x3bbfe32aff7ffbffce5,
      0x3bbff36bff7ffbffc85,2,2,0x3bbff37bff7ffbffc84,0x3bbff37fff7ffbffc64,0x3bbff77fff7ffbffc63,2,0x3bbfe23afe3ffaffd26,0x3bbff23ffe3ffaffcc6,0x3bbff63ffe3ffaffcc5,2,0x3bbff33ffe3ffaffcc5,
      0x3bbff37ffe3ffbffc85,2,0x3bbff37fff3ffbffc84,0x3bbff37fff7ffbffc64,2,2,0x3fafe22afe7efeffd07,2,0x3fafe62afe7efeffd06,2,2,0x3ba223a2fa22faffdcc,
      0x3ba233e3fa22fbffd4c,0x3be237e3fa22fbffd4a,2,0x3fe277e3fa62fbffcea,0x3fe677e3fe62fbffce8,2,2,0x3fe7f7e3fa62fbffce7,0x3feff7e3fa62fbffcc7,2,2,2,
      0x3fe277e3ffe2fbffce7,0,0x3fe277e3ffe3fbffcc7,2,2,0x3ba237f3fa22fbffd4a,2,0x3bb237f7fa22fbffd0a,0x3bb637fffa22fbffd08,0x3bbe3ffffa22fbffcc8,0,0x3bbebffffa2afbffcc6,
      0x3bbefffffa2afbffca6,2,0x3bbebffffa2efbffca6,2,2,0x3bb737f7fa32fbffd07,2,0x3bb777f7fa33fbffcc7,2,0x3bb777f7fb33fbffcc6,0x3bb777f7fb73fbffca6,2,
      0x3bb737f7fa37fbffcc7,2,0x3bb737f7fb37fbffcc6,0x3bb737f7fb77fbffca6,2,0x3ba333f3fa22fbffd4a,0x3bb333f7fa22fbffd0a,0x3bb737fffa22fbffd07,0x3bbf3ffffa22fbffcc7,0,2,2,
      2,0x3bb733f7fa32fbffd08,2,0x3bb733f7fa37fbffcc8,0x3bb733f7fe3ffbffcc6,0x3bbf33f7fe3ffbffca6,2,2,0x3bb733f7fb37fbffcc7,0x3bb733f7fb77fbffca7,2,0x3bb373f3fa23fbffcea,
      0x3bf7f3f3fa23fbffce7,0x3bfff3f3fa23fbffcc7,2,2,2,0x3bb773f3fa33fbffce8,2,0x3bb773f3fa37fbffcc8,0x3bb773f3fe3ffbffcc6,0x3bbf73f3fe3ffbffca6,2,2,
      0x3bb373f3fb33fbffce8,0x3bb373f3fb37fbffcc8,2,0x3bb373f3fb73fbffcc8,2,0x3ba233e3fb22fbffd4b,0x3ba233e3fb63fbffd0b,0x3be233e3ffe3fbffd08,0,2,0x3fe273e3ffe3fbffcc8,0x3fe677e3ffe3fbffcc6,
      2,2,2,0x3ba333e3fb73fbffd09,0x3bb333e3fb77fbffcc9,0x3bb733e3ff7ffbffcc6,0x3bbf33e3ff7ffbffca6,2,2,2,0x3bb733f3fb77fbffcc7,2,
      0x3bb733f7fb77fbffca7,0x3bb737fffb77fbffca5,2,2,0x3bb373e3fb73fbffcc9,0x3bf7f3e3fb73fbffcc6,0x3bfff3e3fb73fbffca6,2,2,0x3ff7f3e3fb73fbffca6,2,0x3bb773f3fb73fbffcc7,
      2,0x3bb773f7fb73fbffca7,0x3bb777fffb73fbffca5,2,2,0x3ba22be2fa22faffd8c,0x3be22fe2fa22faffd8a,0x3fe23fe6fa22feffd0a,0x3fe23ff6fa22feffd09,0x3ff23ff7fa22feffcc9,0x3ff33ff7fa22feffcc8,2,
      0x3ff73ff7fa32feffcc6,2,2,2,0x3fe63ffefa22feffd07,0x3fee3ffefa22feffce7,2,0x3ff63ffffa22feffcc7,0x3ff73ffffa22feffcc6,2,2,2,
      0x3fe63fe6fe22feffd08,2,0x3fe63fe6fe66feffcc8,0x3fe63fe6ffe6feffcc6,0,2,0x3fe63fe6fe7efeffcc6,0x3fee3fe6fe7efeffca6,2,2,0x3fe23fe6fe22feffd09,0x3fe23fe6fe66feffcc9,
      0x3fe23fe6ffe6feffcc7,0,2,0x3fe63fe6fe7efeffcc6,0x3fee3fe6fe7efeffca6,2,2,2,0x3fe26fe2fa62faffd2a,0x3fe66fe2fe62faffd28,2,0x3fe66fe2fe66feffce8,
      0x3fe66fe2fe7efeffce6,0x3fee6fe2fe7efeffcc6,2,0x3ff66fe2fe7ffeffca6,2,2,0,0x3fe7efe2fa62faffd27,0x3fefefe2fa62faffd07,2,0x3ff7efe3fa63faffcc7,2,
      0x3ff7eff3fa63faffcc6,2,2,2,0x3fe26fe2ffe2faffd27,0,0x3fe26fe2ffe3fbffce7,2,0,0x3fe26fe2ffe6feffce7,2,0,
      0x3ba22feafa22faffd8a,0x3fa23feefa22feffd0a,0x3fa23ffefa22feffd09,0x3fb23ffffa22feffcc9,0x3fb33ffffa22feffcc8,2,0x3fb73ffffa32feffcc6,2,2,2,0x3fa63ffefa22feffd08,0x3fb63ffffa22feffcc8,
      0x3fb73ffffa22feffcc7,2,0x3fb73ffffa32feffcc6,2,2,2,0x3fe63feefe22feffd07,0x3fe67feefe62feffcc7,2,2,2,0x3fe63feefe66feffcc7,
      2,2,0x3fa23feefe22feffd09,0x3fa23feefe66feffcc9,0x3fe23feeffe6feffcc6,0,2,0x3fe27feeffe6feffca6,2,0x3fa63feefe7efeffcc6,0x3fae3feefe7efeffca6,0x3faebfeefe7efeffca5,
      0x3faeffeefe7efeffc85,2,2,2,0x3baa2feefa22faffd4a,0x3bae2ffefa22faffd48,0x3bbe3ffffa22faffce8,0x3bbf3ffffa22faffce7,0x3bbf7ffffa23faffca7,0x3bfffffffa23faffca5,0,2,
      0x3bbf7ffffb33faffca5,0x3bbf7ffffb37faffc85,2,2,0,0x3bbf3ffffa32faffce6,0x3bbf7ffffa33faffca6,2,0x3bbf7ffffb33faffca5,2,0x3bbf3ffffa37faffca6,2,
      0x3bbf3ffffb37faffca5,2,0x3fbe6ffefa26faffcc8,0x3fbf6ffefa36faffcc6,2,0x3fbf6ffefa37faffca6,0x3fbf6ffefb37faffca5,2,2,0x3ffe6ffefe26faffcc6,0x3ffe6ffefe66faffca6,2,
      2,2,0x3baeafeefa2afaffd47,0x3fbeefeefa2efaffcc7,2,2,2,2,0x3baeefeefa2afaffd27,2,0x3baeafeefa2efaffd27,2
    ] = some [] := by decide +kernel

private theorem chunk_41 :
    checkFlat 20 55 true 0xe880808be88bebff 18 14 6 [
      0x3a3a2022fa22faffdee,0x3a3f2032fa32faffdea,0x3e3f6036fa36faffd6a,0x3e7fe036fa36faffd68,0x3effe036fa36faffd48,2,0x3fffe076fa76faffce8,2,2,2,2,2,
      0x3e3f643efa36faffd68,0x3e3f6c3efa36faffd48,0x3e3f6cbefa36faffd47,0x3ebf6efefa36faffce7,2,0x3ebf6ffefa36faffce6,2,2,0x3e3f7c7efa36feffce8,0x3e3f7cfefa36feffce7,2,0x3e3f7d7efa36feffce7,
      2,2,0x3e3f7c7efe36feffce7,0x3e3f7c7efe76feffcc7,2,0x3e3f6036fe3efaffd68,0,0x3e3f6036fe7efeffd28,2,0x3e3f6436fe7efeffd27,0x3e3f7c76fe7efeffcc7,2,
      0x3e3f7d76fe7efeffcc6,2,2,0x3b3f6033fa33faffd6a,0x3b7fe033fa33faffd68,0x3bffe033fa33faffd48,2,0x3fffe073fa73faffce8,2,2,2,2,
      2,0x3b3f6133fa33faffd69,0x3b3f7373fa33fbffce9,0x3b3f73f3fa33fbffce8,2,2,0x3b3f7773fa33fbffce8,2,0x3b3f7373fb33fbffce8,0x3b3f7373fb73fbffcc8,2,0x3b3f6033fb33faffd69,
      0x3b3f6033fb73fbffd29,2,0x3b3f6133fb73fbffd28,0x3b3f7373fb73fbffcc8,0x3b3f73f3fb73fbffcc7,2,2,0x3b3f7773fb73fbffcc7,2,0x3a3f3037fa32faffd8a,0x3a3f343ffa32faffd88,0x3a3f3c3ffa32faffd68,
      0x3a3f3cbffa32faffd67,0x3abf3efffa32faffd07,2,0x3abf3ffffa32faffd06,0x3bbf3ffffa32fbffcc6,2,0x3bbf3ffffb32fbffcc5,0x3bbf3ffffb73fbffc85,2,0,2,0x3e3f3c7ffa32feffd08,
      0x3e3f3cfffa32feffd07,0x3ebf3efffa32feffcc7,0x3ebf3ffffa32feffcc6,2,2,2,2,0x3e3f3c7ffe32feffd07,0x3e3f3c7ffe76feffcc7,2,2,0x3a3f3137fa32faffd89,
      0x3b3f3377fa32fbffd09,0x3b3f33f7fa32fbffd08,0x3bbf3bf7fa32fbffcc8,0x3bbf3ffffa32fbffcc6,2,0,2,2,0x3b7f3377fb32fbffd07,2,0x3b7f3377fb73fbffcc7,2,
      0,0x3b3f3377fb32fbffd08,0x3b3f3377fb73fbffcc8,2,0,0x3a3f3537fa32faffd88,0x3e3f3d77fa32feffd08,2,2,2,0x3e3f3d77fe32feffd07,0x3e3f3d77fe76feffcc7,
      2,2,0x3b3f3777fa32fbffd08,0x3b3f37f7fa32fbffd07,0x3bbf3ff7fa32fbffcc7,2,2,2,2,0x3b3f3777fb32fbffd07,0x3b3f3777fb73fbffcc7,2,
      0,0x3a3f2032fa37faffdaa,0x3a3f2032fe3ffaffda8,0,0x3e3f2032fe7ffeffd48,2,0x3e3f2432fe7ffeffd47,0x3e3f3c76fe7ffeffcc7,2,0x3e3f3d76fe7ffeffcc6,2,2,
      2,2,0x3a3f2032fb37faffda9,0x3b3f2032fb77fbffd49,2,0x3b3f2132fb77fbffd48,0x3b3f3373fb77fbffcc8,0x3b3f33f3fb77fbffcc7,2,2,0x3b3f3773fb77fbffcc7,2,
      0,0x3b7f2132fb77fbffd47,0x3fff6172fb77fbffcc7,2,2,2,2,0x3b7f3373fb77fbffcc7,0x3b7f33f3fb77fbffcc6,2,2,0x3b7f3773fb77fbffcc6,
      2,0,0x3a3ea02afa2afaffdea,0x3e3ee02efa2efaffd6a,0x3e7fe02efa2efaffd68,0x3f7fe02ffa2ffaffd08,2,2,2,0x3fffe06efa6efaffce8,2,2,
      2,2,2,0x3e3ee43efa2efaffd68,0x3e3ef43ffa2efaffd28,2,0x3e3ef53ffa2efaffd27,2,0x3e3efc7efa2efeffce8,0x3e3efcfefa2efeffce7,2,0x3e3efd7efa2efeffce7,
      2,2,0x3e3efc7efe2efeffce7,0x3e3efc7efe6efeffcc7,2,0x3e3ee02efe3efaffd68,0x3e3ee02efe3ffaffd48,2,0x3e3ee02efe7efeffd28,2,0x3e3ee42efe7efeffd27,0x3e3efc6efe7efeffcc7,
      0x3e3efceefe7efeffcc6,2,2,2,0x3abee02afa2afaffdaa,0x3affe02afa2afaffda8,0x3bffe02bfa2bfaffd48,2,2,2,0x3fffe06afa6afaffd28,2,
      2,2,2,2,0x3a3ea82efa2afaffdaa,0x3a3eac3efa2afaffda8,0x3a3ebc3ffa2afaffd68,2,0x3a3ebd3ffa2afaffd67,0x3b3ebf7ffa2afbffce7,0x3b3ebffffa2afbffce6,0x3bbebffffa2afbffcc6,
      2,2,2,0x3b3ebf7ffb2afbffce6,0x3b3ebf7ffb6bfbffca6,2,2,0x3e3ebc7efa2afeffd28,0x3e3ebd7efa2afeffd27,2,2,2,
      0x3e3ebc7efe2afeffd27,0x3e3ebc7efe6efeffce7,2,0x3e3ebc7efe7efeffce6,0x3e3ebc7efe7ffeffcc6,2,0x3a3eacaefa2afaffda8,0x3e3ebceefa2afeffd28,2,2,2,0x3e3ebceefe2afeffd27,
      0x3e3ebceefe6efeffce7,2,0x3e3ebceefe7efeffce6,0x3e3ebceefe7ffeffcc6,2,0x3abeaeeefa2afaffd48,2,0x3abeafeefa2afaffd47,0x3bbebfeffa2afbffcc7,2,2,2,
      0x3bbebfeffb2afbffcc6,2,2,0x3a3ea02afa2efaffdca,0x3a3ea02afe3efaffdc8,0x3a3ea02afe3ffaffda8,2,0x3e3ea02afe7efeffd68,2,0x3e3ea42afe7efeffd67,0x3e3ebc6efe7efeffce7,0x3e3ebceefe7efeffce6,
      0x3ebebeeefe7efeffca6,0x3ebebfeefe7efeffca5,2,2,2,2,0x3e3ebc7efe7efeffce6,0x3e3ebc7ffe7efeffcc6,2,2,0x3a3ba022fa22faffdec,0x3b3be023fa23faffd6c,
      0x3b7fe023fa23faffd6a,0x3f7fe027fa27faffd0a,0x3f7fe427fe27faffd08,2,0x3f7fe427fe67feffcc8,0x3f7fe427ffe7feffcc6,0x3fffe427ffe7feffca6,0x3fffe4a7ffe7feffca5,2,0x3f7fe427ffe7ffffca6,0x3f7fe527ffe7ffffca5,2,
      0,0x3f7fe43ffa27faffd07,0x3f7fec3ffa27faffce7,0x3f7fecbffa27faffce6,2,0x3f7ff43ffa27faffce7,0x3f7ff53ffa27faffce6,2,2,0x3f7fe027fe3ffaffd07,0,0,
      0x3f7fe027fe7ffeffcc7,2,0x3f7fe427fe7ffeffcc6,2,0x3fffe063fa63faffcea,0x3fffe0e3fae3faffce8,2,0,0x3fffe463fe63faffce8,2,2,0x3fffe5e3fa63faffce7,
      2,2,2,0x3fffe063ffe3faffce7,0,0x3fffe063ffe3fbffcc7,0x3fffe163ffe3fbffcc6,2,2,0x3b7be123fb23faffd69,0x3ffbe163fb63faffce9,0x3ffbe1e3fbe3faffce7,
      2,0,2,0x3ffbe5e3fb63faffce7,2,2,0x3ffbe163ffe3faffce7,0,2,0x3b7bf363fb23fbffce9,0x3b7bf3e3fb23fbffce8,2,
      0x3b7bf7e3fb23fbffce7,2,2,0x3b7bf773fb23fbffce7,2,0x3b7bf777fb23fbffcc7,2,0,0x3b7be123fb63fbffd29,0x3b7be123ffe3fbffd27,0x3bfbe123ffe3fbffd07,0x3bfbe1a3ffe3fbffd06,
      0x3bfbebe3ffe3fbffca6,0x3bfbefe3ffe3fbffca5,2,0,2,0x3f7be123ffe7ffffcc7,2,0x3f7be523ffe7ffffcc6,2,2,0,0x3b3be133fa23faffd6a,
      0x3b3bf137fa23faffd2a,0x3b3ff53ffa23faffd27,0x3b3ffd3ffa23faffd07,0x3b3ffdbffa23faffd06,0x3bbffffffa23faffca6,0x3bfffffffa23faffca5,2,0,2,2,0x3f3ff53ffa27faffce7,2,
      2,0x3b3bf537fa23faffd29,2,0x3b3bf373fa23fbffcea,0x3b3bf3f3fa23fbffce9,2,0x3b7bf7f3fa23fbffce7,2,2,2,0x3b3bf773fa23fbffce9,2,
      0x3b3bf373fb23fbffce9,0x3b3bf373fb63fbffcc9,0x3b7bf373ffe3fbffcc6,0x3bfbf373ffe3fbffca6,0x3bfbf3f3ffe3fbffca5,0x3bfbfbf3ffe3fbffc85,2,2,2,0x3b3be023fb33faffd6a,0x3b3be023fb37faffd4a,0x3b3fe023ff3ffaffd47,
      0,0x3f3fe023ff7ffeffce7,2,0x3f3fe423ff7ffeffce6,2,2,0x3f3fe027ff3ffaffd07,2,2,0x3b3be023fb73fbffd2a,0x3b7be023fff3fbffd27,0x3bfbe023fff3fbffd07,
      0x3bfbe0a3fff3fbffd06,0x3bfbeae3fff3fbffca6,2,0x3bfbebe3fff3fbffca5,0x3bfbfbe3fff3fbffc85,2,2,0x3f7be023fff7ffffcc7,2,0x3f7be423fff7ffffcc6,2,2,
      0x3ffbe063fff3fbffcc7,0x3ffbe0e3fff3fbffcc6,2,2,2,0x3b3be123fb73fbffd29,0x3b3bf363fb73fbffcc9,0x3b3bf3e3fb73fbffcc8,2,0x3b7bf7e3fb73fbffcc6,2,2,
      2,0x3b3bf773fb73fbffcc7,2,0x3b3bf777fb73fbffca7,0x3b3ff77ffb73fbffca5,0x3b3fff7ffb73fbffc85,0x3b3ffffffb73fbffc84,0x3bbffffffb73fbffc64,2,2,0x3abbe022fa22faffdac,0x3affe022fa22faffdaa,
      0x3effe026fa26faffd4a,0x3effe426fe26faffd48,0x3efffc66fe26feffcc8,0x3efffceefe26feffcc6,0x3efffeeefe26feffca6,0x3effffeefe26feffca5,2,0,0x3efffd76fe26feffcc6,2,2,0x3efffde6fe26feffcc6,
      2,2,0,0x3effe426fe66feffd08,0x3effe426ffe6feffd06,0,0x3fffe426ffe7ffffca6,2,0x3fffe526ffe7ffffca5,2,0x3fffe526ffe7ffffca5,2,
      0,0x3effe43efa26faffd47,0x3effec3efa26faffd27,0x3effecbefa26faffd26,0x3effeefefa26faffce6,0x3effeffefa26faffce5,2,0x3effeffefa26faffce5,2,0x3efff43ffa26faffd07,0x3efff53ffa26faffd06,2,
      0x3efff53ffa26faffd06,2,0x3efffc7efa26feffcc7,0x3efffcfefa26feffcc6,0x3efffefefa26feffca6,0x3efffffefa26feffca5,2,0x3efffd7efa26feffcc6,2,2,0x3efffc7efe26feffcc6,0x3efffc7efe66feffca6,
      2,0x3effe026fe3efaffd47,0,0x3effe026fe3ffaffd27,0x3effe026ff3ffaffd26,0x3fffe026ff7ffbffcc6,2,0x3fffe126ff7ffbffcc5,2,0x3fffe126ff7ffbffcc5,2,0x3effe026fe7efeffd07,
      2,0x3effe426fe7efeffd06,0x3efffc66fe7efeffca6,2,2,2,0x3fffe062fa62faffd2a,0x3fffe162fb62faffd28,2,0x3fffe162fb63fbffce8,0x3fffe162fb73fbffce7,0x3fffe162fb77fbffcc7,
      0x3fffe162ff7ffbffcc5,0,0x3fffe162ff7fffffca5,0x3fffe562ff7fffffca4,2,0,0x3fffe462fe62faffd28,2,0x3fffe462fe66feffce8,0x3fffe462fe7efeffce6,0,0x3fffe462fe7ffeffcc6,
      0x3fffe462ff7ffeffcc5,0x3fffe462ff7fffffca5,0x3fffe562ff7fffffca4,2,0,0x3fffe5e2fa62faffd27,0x3fffefe2fa62faffce7,0,0x3fffefeafa62faffce6,0x3fffefeefa62faffcc6,0x3fffeffefa62faffcc5,2,
      2,2,0x3fffe062ffe2faffd27,0,0x3fffe062ffe3fbffce7,0x3fffe062fff3fbffce6,0x3fffe062fff7fbffcc6,2,0x3fffe162ffe3fbffce6,2,0x3fffe062ffe6feffce7,2,
      0x3fffe462ffe6feffce6,2,0x3afbe0a2faa2faffda9,0x3ffbe0e2fae2faffd29,0x3ffbe1e2fbe2faffd27,2,0x3ffbe1e2fbe3fbffce7,0x3ffbe1e2fbf3fbffce6,0x3ffbe1e2fbf7fbffcc6,2,0,2,
      0x3ffbe5e2fae2faffd27,2,2,0x3ffbe0e2ffe2faffd27,0x3ffbe0e2ffe3fbffce7,0x3ffbe0e2fff3fbffce6,0x3ffbe0e2fff7fbffcc6,2,0x3ffbe1e2ffe3fbffce6,2,0x3ffbe0e2ffe6feffce7,2,
      0x3ffbe4e2ffe6feffce6,2,0x3afbeae2faa2faffd49,0x3afbefe2faa2faffd47,0x3bfbffe3faa2fbffcc7,0x3bfbfff3faa2fbffcc6,0x3bfbfff7faa2fbffca6,2,0x3bfbfff3faa2fbffcc6,0x3bfbfff7faa2fbffca6,2,0x3bfbffe3fba2fbffcc6,
      2,0x3bfbffe3fba2fbffcc6,2,0x3efbffe6faa2feffcc7,0x3efbfff6faa2feffcc6,2,2,2,0x3efbffe6fea2feffcc6,2,0x3afbebe2faa2faffd48,0x3bfbfbe3faa2fbffcc8,
      0x3bfbfff3faa2fbffcc6,2,0x3bfbfff7faa2fbffca6,2,0x3bfbfbf3faa2fbffcc7,0x3bfbfbf7faa2fbffca7,2,0x3bfbfbe3fba2fbffcc7,2,0x3bfbfbe3fba2fbffcc7,2,0x3afbeeeafaa2faffd47,
      0x3efbfeeefaa2feffcc7,2,2,2,0x3efbfeeefea2feffcc6,2,0x3afbeeeefaa2faffd27,2,0x3afbe0a2fae2faffd89,0x3afbe0a2ffe2faffd87,0x3bfbe0a2ffe3fbffd27,0x3bfbe0a2fff3fbffd26,
      0x3bfbe0a2fff7fbffd06,2,0x3bfbe1a2ffe3fbffd26,0x3bfbf3e3ffe3fbffca6,0,0x3bfbf7e3ffe3fbffca5,2,2,0x3bfbf3f3ffe3fbffca5,0x3bfbf3f7ffe3fbffc85,2,0x3bfbe1a2ffe3fbffd26,
      0x3bfbf3e3ffe3fbffca6,0,0x3bfbf7e3ffe3fbffca5,2,2,0x3bfbf3f3ffe3fbffca5,0x3bfbf3f7ffe3fbffc85,2,0x3efbe0a2ffe6feffd27,2,0x3efbe4a2ffe6feffd26,0x3efbfce6ffe6feffca6,
      2,2,0x3efbfde6ffe6feffca5,2,2,2
    ] = some [] := by decide +kernel

/-- Exact upper bound: no snake in `Q_6` has length greater than `26`. -/
public theorem snake_six_upper : UpperBound 6 26 := by
  apply upper_six_of_cert
  intro f trans hlt hinj htrans_lt htrans_eq hapart hf0 hf1 hf2 hcanon
  have hb0 : (forb6 0 ||| forb6 1) = 0x30003033f := by decide
  have hbu2 : (0x30003033f : Nat).testBit (f 2) = true := by rw [hf2]; decide
  have hav2 : ∀ j, 2 < j → j ≤ 27 → (0x30003033f : Nat).testBit (f j) = false := by
    intro j hj hj27
    rw [← hb0, Nat.testBit_or, ← hf0, ← hf1, hapart 0 j (by omega) hj27, hapart 1 j (by omega) hj27]
    rfl
  refine step_refutes f trans hlt htrans_lt htrans_eq hapart
    (rem := 24) (i := 2) (u := 3) (blocked := 0x30003033f) (nu := 2)
    (by omega) hf2 hav2 hcanon ?_
  intro k_2 hkl hkle hkb hf_3 hbu_3 hav_3 hcan_3
  have hnb_3 : (0x30003033f ||| forb6 3) = 0xb000b0bbf := by decide
  rw [hnb_3] at hbu_3 hav_3
  interval_cases k_2
  · exact absurd hkb (by decide)
  · exact absurd hkb (by decide)
  · have hv_3 : (3 ^^^ (1 <<< 2)) = 7 := by decide
    rw [hv_3] at hf_3
    have hnu_3 : (if Nat.beq 2 2 then 2 + 1 else 2) = 3 := by decide
    rw [hnu_3] at hcan_3
    refine step_refutes f trans hlt htrans_lt htrans_eq hapart
      (rem := 23) (i := 3) (u := 7) (blocked := 0xb000b0bbf) (nu := 3)
      (by omega) hf_3 hav_3 hcan_3 ?_
    intro k_3 hkl hkle hkb hf_4 hbu_4 hav_4 hcan_4
    have hnb_4 : (0xb000b0bbf ||| forb6 7) = 0x8b008b8bff := by decide
    rw [hnb_4] at hbu_4 hav_4
    interval_cases k_3
    · have hv_4 : (7 ^^^ (1 <<< 0)) = 6 := by decide
      rw [hv_4] at hf_4
      have hnu_4 : (if Nat.beq 0 3 then 3 + 1 else 3) = 3 := by decide
      rw [hnu_4] at hcan_4
      refine step_refutes f trans hlt htrans_lt htrans_eq hapart
        (rem := 22) (i := 4) (u := 6) (blocked := 0x8b008b8bff) (nu := 3)
        (by omega) hf_4 hav_4 hcan_4 ?_
      intro k_4 hkl hkle hkb hf_5 hbu_5 hav_5 hcan_5
      have hnb_5 : (0x8b008b8bff ||| forb6 6) = 0xcb00cbcbff := by decide
      rw [hnb_5] at hbu_5 hav_5
      interval_cases k_4
      · exact absurd hkb (by decide)
      · exact absurd hkb (by decide)
      · exact absurd hkb (by decide)
      · have hv_5 : (6 ^^^ (1 <<< 3)) = 14 := by decide
        rw [hv_5] at hf_5
        have hnu_5 : (if Nat.beq 3 3 then 3 + 1 else 3) = 4 := by decide
        rw [hnu_5] at hcan_5
        refine step_refutes f trans hlt htrans_lt htrans_eq hapart
          (rem := 21) (i := 5) (u := 14) (blocked := 0xcb00cbcbff) (nu := 4)
          (by omega) hf_5 hav_5 hcan_5 ?_
        intro k_5 hkl hkle hkb hf_6 hbu_6 hav_6 hcan_6
        have hnb_6 : (0xcb00cbcbff ||| forb6 14) = 0x40cb40cbdfff := by decide
        rw [hnb_6] at hbu_6 hav_6
        interval_cases k_5
        · exact absurd hkb (by decide)
        · have hv_6 : (14 ^^^ (1 <<< 1)) = 12 := by decide
          rw [hv_6] at hf_6
          have hnu_6 : (if Nat.beq 1 4 then 4 + 1 else 4) = 4 := by decide
          rw [hnu_6] at hcan_6
          refine step_refutes f trans hlt htrans_lt htrans_eq hapart
            (rem := 20) (i := 6) (u := 12) (blocked := 0x40cb40cbdfff) (nu := 4)
            (by omega) hf_6 hav_6 hcan_6 ?_
          intro k_6 hkl hkle hkb hf_7 hbu_7 hav_7 hcan_7
          have hnb_7 : (0x40cb40cbdfff ||| forb6 12) = 0x50cb50cbffff := by decide
          rw [hnb_7] at hbu_7 hav_7
          interval_cases k_6
          · have hv_7 : (12 ^^^ (1 <<< 0)) = 13 := by decide
            rw [hv_7] at hf_7
            have hnu_7 : (if Nat.beq 0 4 then 4 + 1 else 4) = 4 := by decide
            rw [hnu_7] at hcan_7
            exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
              (rem := 20) (i := 7) (u := 13) (blocked := 0x50cb50cbffff) (remE := 18) (remO := 16) (nu := 4)
              (by omega) hf_7 hbu_7 hav_7 hcan_7
              (by decide) (by decide) (by decide) chunk_0
          · exact absurd hkb (by decide)
          · exact absurd hkb (by decide)
          · exact absurd hkb (by decide)
          · have hv_7 : (12 ^^^ (1 <<< 4)) = 28 := by decide
            rw [hv_7] at hf_7
            have hnu_7 : (if Nat.beq 4 4 then 4 + 1 else 4) = 5 := by decide
            rw [hnu_7] at hcan_7
            exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
              (rem := 20) (i := 7) (u := 28) (blocked := 0x50cb50cbffff) (remE := 18) (remO := 16) (nu := 5)
              (by omega) hf_7 hbu_7 hav_7 hcan_7
              (by decide) (by decide) (by decide) chunk_1
        · have hv_6 : (14 ^^^ (1 <<< 2)) = 10 := by decide
          rw [hv_6] at hf_6
          have hnu_6 : (if Nat.beq 2 4 then 4 + 1 else 4) = 4 := by decide
          rw [hnu_6] at hcan_6
          refine step_refutes f trans hlt htrans_lt htrans_eq hapart
            (rem := 20) (i := 6) (u := 10) (blocked := 0x40cb40cbdfff) (nu := 4)
            (by omega) hf_6 hav_6 hcan_6 ?_
          intro k_6 hkl hkle hkb hf_7 hbu_7 hav_7 hcan_7
          have hnb_7 : (0x40cb40cbdfff ||| forb6 10) = 0x44cb44cbdfff := by decide
          rw [hnb_7] at hbu_7 hav_7
          interval_cases k_6
          · exact absurd hkb (by decide)
          · exact absurd hkb (by decide)
          · exact absurd hkb (by decide)
          · exact absurd hkb (by decide)
          · have hv_7 : (10 ^^^ (1 <<< 4)) = 26 := by decide
            rw [hv_7] at hf_7
            have hnu_7 : (if Nat.beq 4 4 then 4 + 1 else 4) = 5 := by decide
            rw [hnu_7] at hcan_7
            refine step_refutes f trans hlt htrans_lt htrans_eq hapart
              (rem := 19) (i := 7) (u := 26) (blocked := 0x44cb44cbdfff) (nu := 5)
              (by omega) hf_7 hav_7 hcan_7 ?_
            intro k_7 hkl hkle hkb hf_8 hbu_8 hav_8 hcan_8
            have hnb_8 : (0x44cb44cbdfff ||| forb6 26) = 0x40044cb4dcfdfff := by decide
            rw [hnb_8] at hbu_8 hav_8
            interval_cases k_7
            · have hv_8 : (26 ^^^ (1 <<< 0)) = 27 := by decide
              rw [hv_8] at hf_8
              have hnu_8 : (if Nat.beq 0 5 then 5 + 1 else 5) = 5 := by decide
              rw [hnu_8] at hcan_8
              exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
                (rem := 19) (i := 8) (u := 27) (blocked := 0x40044cb4dcfdfff) (remE := 14) (remO := 17) (nu := 5)
                (by omega) hf_8 hbu_8 hav_8 hcan_8
                (by decide) (by decide) (by decide) chunk_2
            · have hv_8 : (26 ^^^ (1 <<< 1)) = 24 := by decide
              rw [hv_8] at hf_8
              have hnu_8 : (if Nat.beq 1 5 then 5 + 1 else 5) = 5 := by decide
              rw [hnu_8] at hcan_8
              exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
                (rem := 19) (i := 8) (u := 24) (blocked := 0x40044cb4dcfdfff) (remE := 14) (remO := 17) (nu := 5)
                (by omega) hf_8 hbu_8 hav_8 hcan_8
                (by decide) (by decide) (by decide) chunk_3
            · exact absurd hkb (by decide)
            · have hv_8 : (26 ^^^ (1 <<< 3)) = 18 := by decide
              rw [hv_8] at hf_8
              have hnu_8 : (if Nat.beq 3 5 then 5 + 1 else 5) = 5 := by decide
              rw [hnu_8] at hcan_8
              exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
                (rem := 19) (i := 8) (u := 18) (blocked := 0x40044cb4dcfdfff) (remE := 14) (remO := 17) (nu := 5)
                (by omega) hf_8 hbu_8 hav_8 hcan_8
                (by decide) (by decide) (by decide) chunk_4
            · exact absurd hkb (by decide)
            · have hv_8 : (26 ^^^ (1 <<< 5)) = 58 := by decide
              rw [hv_8] at hf_8
              have hnu_8 : (if Nat.beq 5 5 then 5 + 1 else 5) = 6 := by decide
              rw [hnu_8] at hcan_8
              exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
                (rem := 19) (i := 8) (u := 58) (blocked := 0x40044cb4dcfdfff) (remE := 14) (remO := 17) (nu := 6)
                (by omega) hf_8 hbu_8 hav_8 hcan_8
                (by decide) (by decide) (by decide) chunk_5
        · exact absurd hkb (by decide)
        · have hv_6 : (14 ^^^ (1 <<< 4)) = 30 := by decide
          rw [hv_6] at hf_6
          have hnu_6 : (if Nat.beq 4 4 then 4 + 1 else 4) = 5 := by decide
          rw [hnu_6] at hcan_6
          refine step_refutes f trans hlt htrans_lt htrans_eq hapart
            (rem := 20) (i := 6) (u := 30) (blocked := 0x40cb40cbdfff) (nu := 5)
            (by omega) hf_6 hav_6 hcan_6 ?_
          intro k_6 hkl hkle hkb hf_7 hbu_7 hav_7 hcan_7
          have hnb_7 : (0x40cb40cbdfff ||| forb6 30) = 0x400040cbd4cbdfff := by decide
          rw [hnb_7] at hbu_7 hav_7
          interval_cases k_6
          · have hv_7 : (30 ^^^ (1 <<< 0)) = 31 := by decide
            rw [hv_7] at hf_7
            have hnu_7 : (if Nat.beq 0 5 then 5 + 1 else 5) = 5 := by decide
            rw [hnu_7] at hcan_7
            exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
              (rem := 20) (i := 7) (u := 31) (blocked := 0x400040cbd4cbdfff) (remE := 18) (remO := 15) (nu := 5)
              (by omega) hf_7 hbu_7 hav_7 hcan_7
              (by decide) (by decide) (by decide) chunk_6
          · have hv_7 : (30 ^^^ (1 <<< 1)) = 28 := by decide
            rw [hv_7] at hf_7
            have hnu_7 : (if Nat.beq 1 5 then 5 + 1 else 5) = 5 := by decide
            rw [hnu_7] at hcan_7
            exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
              (rem := 20) (i := 7) (u := 28) (blocked := 0x400040cbd4cbdfff) (remE := 18) (remO := 15) (nu := 5)
              (by omega) hf_7 hbu_7 hav_7 hcan_7
              (by decide) (by decide) (by decide) chunk_7
          · have hv_7 : (30 ^^^ (1 <<< 2)) = 26 := by decide
            rw [hv_7] at hf_7
            have hnu_7 : (if Nat.beq 2 5 then 5 + 1 else 5) = 5 := by decide
            rw [hnu_7] at hcan_7
            exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
              (rem := 20) (i := 7) (u := 26) (blocked := 0x400040cbd4cbdfff) (remE := 18) (remO := 15) (nu := 5)
              (by omega) hf_7 hbu_7 hav_7 hcan_7
              (by decide) (by decide) (by decide) chunk_8
          · exact absurd hkb (by decide)
          · exact absurd hkb (by decide)
          · have hv_7 : (30 ^^^ (1 <<< 5)) = 62 := by decide
            rw [hv_7] at hf_7
            have hnu_7 : (if Nat.beq 5 5 then 5 + 1 else 5) = 6 := by decide
            rw [hnu_7] at hcan_7
            exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
              (rem := 20) (i := 7) (u := 62) (blocked := 0x400040cbd4cbdfff) (remE := 18) (remO := 15) (nu := 6)
              (by omega) hf_7 hbu_7 hav_7 hcan_7
              (by decide) (by decide) (by decide) chunk_9
    · exact absurd hkb (by decide)
    · exact absurd hkb (by decide)
    · have hv_4 : (7 ^^^ (1 <<< 3)) = 15 := by decide
      rw [hv_4] at hf_4
      have hnu_4 : (if Nat.beq 3 3 then 3 + 1 else 3) = 4 := by decide
      rw [hnu_4] at hcan_4
      refine step_refutes f trans hlt htrans_lt htrans_eq hapart
        (rem := 22) (i := 4) (u := 15) (blocked := 0x8b008b8bff) (nu := 4)
        (by omega) hf_4 hav_4 hcan_4 ?_
      intro k_4 hkl hkle hkb hf_5 hbu_5 hav_5 hcan_5
      have hnb_5 : (0x8b008b8bff ||| forb6 15) = 0x808b808bebff := by decide
      rw [hnb_5] at hbu_5 hav_5
      interval_cases k_4
      · have hv_5 : (15 ^^^ (1 <<< 0)) = 14 := by decide
        rw [hv_5] at hf_5
        have hnu_5 : (if Nat.beq 0 4 then 4 + 1 else 4) = 4 := by decide
        rw [hnu_5] at hcan_5
        refine step_refutes f trans hlt htrans_lt htrans_eq hapart
          (rem := 21) (i := 5) (u := 14) (blocked := 0x808b808bebff) (nu := 4)
          (by omega) hf_5 hav_5 hcan_5 ?_
        intro k_5 hkl hkle hkb hf_6 hbu_6 hav_6 hcan_6
        have hnb_6 : (0x808b808bebff ||| forb6 14) = 0xc08bc08bffff := by decide
        rw [hnb_6] at hbu_6 hav_6
        interval_cases k_5
        · exact absurd hkb (by decide)
        · have hv_6 : (14 ^^^ (1 <<< 1)) = 12 := by decide
          rw [hv_6] at hf_6
          have hnu_6 : (if Nat.beq 1 4 then 4 + 1 else 4) = 4 := by decide
          rw [hnu_6] at hcan_6
          refine step_refutes f trans hlt htrans_lt htrans_eq hapart
            (rem := 20) (i := 6) (u := 12) (blocked := 0xc08bc08bffff) (nu := 4)
            (by omega) hf_6 hav_6 hcan_6 ?_
          intro k_6 hkl hkle hkb hf_7 hbu_7 hav_7 hcan_7
          have hnb_7 : (0xc08bc08bffff ||| forb6 12) = 0xd08bd08bffff := by decide
          rw [hnb_7] at hbu_7 hav_7
          interval_cases k_6
          · exact absurd hkb (by decide)
          · exact absurd hkb (by decide)
          · exact absurd hkb (by decide)
          · exact absurd hkb (by decide)
          · have hv_7 : (12 ^^^ (1 <<< 4)) = 28 := by decide
            rw [hv_7] at hf_7
            have hnu_7 : (if Nat.beq 4 4 then 4 + 1 else 4) = 5 := by decide
            rw [hnu_7] at hcan_7
            refine step_refutes f trans hlt htrans_lt htrans_eq hapart
              (rem := 19) (i := 7) (u := 28) (blocked := 0xd08bd08bffff) (nu := 5)
              (by omega) hf_7 hav_7 hcan_7 ?_
            intro k_7 hkl hkle hkb hf_8 hbu_8 hav_8 hcan_8
            have hnb_8 : (0xd08bd08bffff ||| forb6 28) = 0x1000d08bf19bffff := by decide
            rw [hnb_8] at hbu_8 hav_8
            interval_cases k_7
            · have hv_8 : (28 ^^^ (1 <<< 0)) = 29 := by decide
              rw [hv_8] at hf_8
              have hnu_8 : (if Nat.beq 0 5 then 5 + 1 else 5) = 5 := by decide
              rw [hnu_8] at hcan_8
              exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
                (rem := 19) (i := 8) (u := 29) (blocked := 0x1000d08bf19bffff) (remE := 14) (remO := 16) (nu := 5)
                (by omega) hf_8 hbu_8 hav_8 hcan_8
                (by decide) (by decide) (by decide) chunk_10
            · exact absurd hkb (by decide)
            · have hv_8 : (28 ^^^ (1 <<< 2)) = 24 := by decide
              rw [hv_8] at hf_8
              have hnu_8 : (if Nat.beq 2 5 then 5 + 1 else 5) = 5 := by decide
              rw [hnu_8] at hcan_8
              exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
                (rem := 19) (i := 8) (u := 24) (blocked := 0x1000d08bf19bffff) (remE := 14) (remO := 16) (nu := 5)
                (by omega) hf_8 hbu_8 hav_8 hcan_8
                (by decide) (by decide) (by decide) chunk_11
            · have hv_8 : (28 ^^^ (1 <<< 3)) = 20 := by decide
              rw [hv_8] at hf_8
              have hnu_8 : (if Nat.beq 3 5 then 5 + 1 else 5) = 5 := by decide
              rw [hnu_8] at hcan_8
              exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
                (rem := 19) (i := 8) (u := 20) (blocked := 0x1000d08bf19bffff) (remE := 14) (remO := 16) (nu := 5)
                (by omega) hf_8 hbu_8 hav_8 hcan_8
                (by decide) (by decide) (by decide) chunk_12
            · exact absurd hkb (by decide)
            · have hv_8 : (28 ^^^ (1 <<< 5)) = 60 := by decide
              rw [hv_8] at hf_8
              have hnu_8 : (if Nat.beq 5 5 then 5 + 1 else 5) = 6 := by decide
              rw [hnu_8] at hcan_8
              exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
                (rem := 19) (i := 8) (u := 60) (blocked := 0x1000d08bf19bffff) (remE := 14) (remO := 16) (nu := 6)
                (by omega) hf_8 hbu_8 hav_8 hcan_8
                (by decide) (by decide) (by decide) chunk_13
        · have hv_6 : (14 ^^^ (1 <<< 2)) = 10 := by decide
          rw [hv_6] at hf_6
          have hnu_6 : (if Nat.beq 2 4 then 4 + 1 else 4) = 4 := by decide
          rw [hnu_6] at hcan_6
          refine step_refutes f trans hlt htrans_lt htrans_eq hapart
            (rem := 20) (i := 6) (u := 10) (blocked := 0xc08bc08bffff) (nu := 4)
            (by omega) hf_6 hav_6 hcan_6 ?_
          intro k_6 hkl hkle hkb hf_7 hbu_7 hav_7 hcan_7
          have hnb_7 : (0xc08bc08bffff ||| forb6 10) = 0xc48bc48bffff := by decide
          rw [hnb_7] at hbu_7 hav_7
          interval_cases k_6
          · exact absurd hkb (by decide)
          · exact absurd hkb (by decide)
          · exact absurd hkb (by decide)
          · exact absurd hkb (by decide)
          · have hv_7 : (10 ^^^ (1 <<< 4)) = 26 := by decide
            rw [hv_7] at hf_7
            have hnu_7 : (if Nat.beq 4 4 then 4 + 1 else 4) = 5 := by decide
            rw [hnu_7] at hcan_7
            refine step_refutes f trans hlt htrans_lt htrans_eq hapart
              (rem := 19) (i := 7) (u := 26) (blocked := 0xc48bc48bffff) (nu := 5)
              (by omega) hf_7 hav_7 hcan_7 ?_
            intro k_7 hkl hkle hkb hf_8 hbu_8 hav_8 hcan_8
            have hnb_8 : (0xc48bc48bffff ||| forb6 26) = 0x400c48bcd8fffff := by decide
            rw [hnb_8] at hbu_8 hav_8
            interval_cases k_7
            · have hv_8 : (26 ^^^ (1 <<< 0)) = 27 := by decide
              rw [hv_8] at hf_8
              have hnu_8 : (if Nat.beq 0 5 then 5 + 1 else 5) = 5 := by decide
              rw [hnu_8] at hcan_8
              exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
                (rem := 19) (i := 8) (u := 27) (blocked := 0x400c48bcd8fffff) (remE := 14) (remO := 16) (nu := 5)
                (by omega) hf_8 hbu_8 hav_8 hcan_8
                (by decide) (by decide) (by decide) chunk_14
            · have hv_8 : (26 ^^^ (1 <<< 1)) = 24 := by decide
              rw [hv_8] at hf_8
              have hnu_8 : (if Nat.beq 1 5 then 5 + 1 else 5) = 5 := by decide
              rw [hnu_8] at hcan_8
              exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
                (rem := 19) (i := 8) (u := 24) (blocked := 0x400c48bcd8fffff) (remE := 14) (remO := 16) (nu := 5)
                (by omega) hf_8 hbu_8 hav_8 hcan_8
                (by decide) (by decide) (by decide) chunk_15
            · exact absurd hkb (by decide)
            · have hv_8 : (26 ^^^ (1 <<< 3)) = 18 := by decide
              rw [hv_8] at hf_8
              have hnu_8 : (if Nat.beq 3 5 then 5 + 1 else 5) = 5 := by decide
              rw [hnu_8] at hcan_8
              exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
                (rem := 19) (i := 8) (u := 18) (blocked := 0x400c48bcd8fffff) (remE := 14) (remO := 16) (nu := 5)
                (by omega) hf_8 hbu_8 hav_8 hcan_8
                (by decide) (by decide) (by decide) chunk_16
            · exact absurd hkb (by decide)
            · have hv_8 : (26 ^^^ (1 <<< 5)) = 58 := by decide
              rw [hv_8] at hf_8
              have hnu_8 : (if Nat.beq 5 5 then 5 + 1 else 5) = 6 := by decide
              rw [hnu_8] at hcan_8
              exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
                (rem := 19) (i := 8) (u := 58) (blocked := 0x400c48bcd8fffff) (remE := 14) (remO := 16) (nu := 6)
                (by omega) hf_8 hbu_8 hav_8 hcan_8
                (by decide) (by decide) (by decide) chunk_17
        · exact absurd hkb (by decide)
        · have hv_6 : (14 ^^^ (1 <<< 4)) = 30 := by decide
          rw [hv_6] at hf_6
          have hnu_6 : (if Nat.beq 4 4 then 4 + 1 else 4) = 5 := by decide
          rw [hnu_6] at hcan_6
          refine step_refutes f trans hlt htrans_lt htrans_eq hapart
            (rem := 20) (i := 6) (u := 30) (blocked := 0xc08bc08bffff) (nu := 5)
            (by omega) hf_6 hav_6 hcan_6 ?_
          intro k_6 hkl hkle hkb hf_7 hbu_7 hav_7 hcan_7
          have hnb_7 : (0xc08bc08bffff ||| forb6 30) = 0x4000c08bd4cbffff := by decide
          rw [hnb_7] at hbu_7 hav_7
          interval_cases k_6
          · exact absurd hkb (by decide)
          · have hv_7 : (30 ^^^ (1 <<< 1)) = 28 := by decide
            rw [hv_7] at hf_7
            have hnu_7 : (if Nat.beq 1 5 then 5 + 1 else 5) = 5 := by decide
            rw [hnu_7] at hcan_7
            exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
              (rem := 20) (i := 7) (u := 28) (blocked := 0x4000c08bd4cbffff) (remE := 18) (remO := 14) (nu := 5)
              (by omega) hf_7 hbu_7 hav_7 hcan_7
              (by decide) (by decide) (by decide) chunk_18
          · have hv_7 : (30 ^^^ (1 <<< 2)) = 26 := by decide
            rw [hv_7] at hf_7
            have hnu_7 : (if Nat.beq 2 5 then 5 + 1 else 5) = 5 := by decide
            rw [hnu_7] at hcan_7
            exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
              (rem := 20) (i := 7) (u := 26) (blocked := 0x4000c08bd4cbffff) (remE := 18) (remO := 14) (nu := 5)
              (by omega) hf_7 hbu_7 hav_7 hcan_7
              (by decide) (by decide) (by decide) chunk_19
          · have hv_7 : (30 ^^^ (1 <<< 3)) = 22 := by decide
            rw [hv_7] at hf_7
            have hnu_7 : (if Nat.beq 3 5 then 5 + 1 else 5) = 5 := by decide
            rw [hnu_7] at hcan_7
            exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
              (rem := 20) (i := 7) (u := 22) (blocked := 0x4000c08bd4cbffff) (remE := 18) (remO := 14) (nu := 5)
              (by omega) hf_7 hbu_7 hav_7 hcan_7
              (by decide) (by decide) (by decide) chunk_20
          · exact absurd hkb (by decide)
          · have hv_7 : (30 ^^^ (1 <<< 5)) = 62 := by decide
            rw [hv_7] at hf_7
            have hnu_7 : (if Nat.beq 5 5 then 5 + 1 else 5) = 6 := by decide
            rw [hnu_7] at hcan_7
            exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
              (rem := 20) (i := 7) (u := 62) (blocked := 0x4000c08bd4cbffff) (remE := 18) (remO := 14) (nu := 6)
              (by omega) hf_7 hbu_7 hav_7 hcan_7
              (by decide) (by decide) (by decide) chunk_21
      · have hv_5 : (15 ^^^ (1 <<< 1)) = 13 := by decide
        rw [hv_5] at hf_5
        have hnu_5 : (if Nat.beq 1 4 then 4 + 1 else 4) = 4 := by decide
        rw [hnu_5] at hcan_5
        refine step_refutes f trans hlt htrans_lt htrans_eq hapart
          (rem := 21) (i := 5) (u := 13) (blocked := 0x808b808bebff) (nu := 4)
          (by omega) hf_5 hav_5 hcan_5 ?_
        intro k_5 hkl hkle hkb hf_6 hbu_6 hav_6 hcan_6
        have hnb_6 : (0x808b808bebff ||| forb6 13) = 0xa08ba08bfbff := by decide
        rw [hnb_6] at hbu_6 hav_6
        interval_cases k_5
        · have hv_6 : (13 ^^^ (1 <<< 0)) = 12 := by decide
          rw [hv_6] at hf_6
          have hnu_6 : (if Nat.beq 0 4 then 4 + 1 else 4) = 4 := by decide
          rw [hnu_6] at hcan_6
          refine step_refutes f trans hlt htrans_lt htrans_eq hapart
            (rem := 20) (i := 6) (u := 12) (blocked := 0xa08ba08bfbff) (nu := 4)
            (by omega) hf_6 hav_6 hcan_6 ?_
          intro k_6 hkl hkle hkb hf_7 hbu_7 hav_7 hcan_7
          have hnb_7 : (0xa08ba08bfbff ||| forb6 12) = 0xb08bb08bfbff := by decide
          rw [hnb_7] at hbu_7 hav_7
          interval_cases k_6
          · exact absurd hkb (by decide)
          · exact absurd hkb (by decide)
          · exact absurd hkb (by decide)
          · exact absurd hkb (by decide)
          · have hv_7 : (12 ^^^ (1 <<< 4)) = 28 := by decide
            rw [hv_7] at hf_7
            have hnu_7 : (if Nat.beq 4 4 then 4 + 1 else 4) = 5 := by decide
            rw [hnu_7] at hcan_7
            refine step_refutes f trans hlt htrans_lt htrans_eq hapart
              (rem := 19) (i := 7) (u := 28) (blocked := 0xb08bb08bfbff) (nu := 5)
              (by omega) hf_7 hav_7 hcan_7 ?_
            intro k_7 hkl hkle hkb hf_8 hbu_8 hav_8 hcan_8
            have hnb_8 : (0xb08bb08bfbff ||| forb6 28) = 0x1000b08bf19bfbff := by decide
            rw [hnb_8] at hbu_8 hav_8
            interval_cases k_7
            · exact absurd hkb (by decide)
            · have hv_8 : (28 ^^^ (1 <<< 1)) = 30 := by decide
              rw [hv_8] at hf_8
              have hnu_8 : (if Nat.beq 1 5 then 5 + 1 else 5) = 5 := by decide
              rw [hnu_8] at hcan_8
              exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
                (rem := 19) (i := 8) (u := 30) (blocked := 0x1000b08bf19bfbff) (remE := 15) (remO := 16) (nu := 5)
                (by omega) hf_8 hbu_8 hav_8 hcan_8
                (by decide) (by decide) (by decide) chunk_22
            · have hv_8 : (28 ^^^ (1 <<< 2)) = 24 := by decide
              rw [hv_8] at hf_8
              have hnu_8 : (if Nat.beq 2 5 then 5 + 1 else 5) = 5 := by decide
              rw [hnu_8] at hcan_8
              exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
                (rem := 19) (i := 8) (u := 24) (blocked := 0x1000b08bf19bfbff) (remE := 15) (remO := 16) (nu := 5)
                (by omega) hf_8 hbu_8 hav_8 hcan_8
                (by decide) (by decide) (by decide) chunk_23
            · have hv_8 : (28 ^^^ (1 <<< 3)) = 20 := by decide
              rw [hv_8] at hf_8
              have hnu_8 : (if Nat.beq 3 5 then 5 + 1 else 5) = 5 := by decide
              rw [hnu_8] at hcan_8
              exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
                (rem := 19) (i := 8) (u := 20) (blocked := 0x1000b08bf19bfbff) (remE := 15) (remO := 16) (nu := 5)
                (by omega) hf_8 hbu_8 hav_8 hcan_8
                (by decide) (by decide) (by decide) chunk_24
            · exact absurd hkb (by decide)
            · have hv_8 : (28 ^^^ (1 <<< 5)) = 60 := by decide
              rw [hv_8] at hf_8
              have hnu_8 : (if Nat.beq 5 5 then 5 + 1 else 5) = 6 := by decide
              rw [hnu_8] at hcan_8
              exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
                (rem := 19) (i := 8) (u := 60) (blocked := 0x1000b08bf19bfbff) (remE := 15) (remO := 16) (nu := 6)
                (by omega) hf_8 hbu_8 hav_8 hcan_8
                (by decide) (by decide) (by decide) chunk_25
        · exact absurd hkb (by decide)
        · exact absurd hkb (by decide)
        · exact absurd hkb (by decide)
        · have hv_6 : (13 ^^^ (1 <<< 4)) = 29 := by decide
          rw [hv_6] at hf_6
          have hnu_6 : (if Nat.beq 4 4 then 4 + 1 else 4) = 5 := by decide
          rw [hnu_6] at hcan_6
          refine step_refutes f trans hlt htrans_lt htrans_eq hapart
            (rem := 20) (i := 6) (u := 29) (blocked := 0xa08ba08bfbff) (nu := 5)
            (by omega) hf_6 hav_6 hcan_6 ?_
          intro k_6 hkl hkle hkb hf_7 hbu_7 hav_7 hcan_7
          have hnb_7 : (0xa08ba08bfbff ||| forb6 29) = 0x2000a08bb2abfbff := by decide
          rw [hnb_7] at hbu_7 hav_7
          interval_cases k_6
          · have hv_7 : (29 ^^^ (1 <<< 0)) = 28 := by decide
            rw [hv_7] at hf_7
            have hnu_7 : (if Nat.beq 0 5 then 5 + 1 else 5) = 5 := by decide
            rw [hnu_7] at hcan_7
            exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
              (rem := 20) (i := 7) (u := 28) (blocked := 0x2000a08bb2abfbff) (remE := 19) (remO := 14) (nu := 5)
              (by omega) hf_7 hbu_7 hav_7 hcan_7
              (by decide) (by decide) (by decide) chunk_26
          · exact absurd hkb (by decide)
          · have hv_7 : (29 ^^^ (1 <<< 2)) = 25 := by decide
            rw [hv_7] at hf_7
            have hnu_7 : (if Nat.beq 2 5 then 5 + 1 else 5) = 5 := by decide
            rw [hnu_7] at hcan_7
            exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
              (rem := 20) (i := 7) (u := 25) (blocked := 0x2000a08bb2abfbff) (remE := 19) (remO := 14) (nu := 5)
              (by omega) hf_7 hbu_7 hav_7 hcan_7
              (by decide) (by decide) (by decide) chunk_27
          · have hv_7 : (29 ^^^ (1 <<< 3)) = 21 := by decide
            rw [hv_7] at hf_7
            have hnu_7 : (if Nat.beq 3 5 then 5 + 1 else 5) = 5 := by decide
            rw [hnu_7] at hcan_7
            exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
              (rem := 20) (i := 7) (u := 21) (blocked := 0x2000a08bb2abfbff) (remE := 19) (remO := 14) (nu := 5)
              (by omega) hf_7 hbu_7 hav_7 hcan_7
              (by decide) (by decide) (by decide) chunk_28
          · exact absurd hkb (by decide)
          · have hv_7 : (29 ^^^ (1 <<< 5)) = 61 := by decide
            rw [hv_7] at hf_7
            have hnu_7 : (if Nat.beq 5 5 then 5 + 1 else 5) = 6 := by decide
            rw [hnu_7] at hcan_7
            exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
              (rem := 20) (i := 7) (u := 61) (blocked := 0x2000a08bb2abfbff) (remE := 19) (remO := 14) (nu := 6)
              (by omega) hf_7 hbu_7 hav_7 hcan_7
              (by decide) (by decide) (by decide) chunk_29
      · exact absurd hkb (by decide)
      · exact absurd hkb (by decide)
      · have hv_5 : (15 ^^^ (1 <<< 4)) = 31 := by decide
        rw [hv_5] at hf_5
        have hnu_5 : (if Nat.beq 4 4 then 4 + 1 else 4) = 5 := by decide
        rw [hnu_5] at hcan_5
        refine step_refutes f trans hlt htrans_lt htrans_eq hapart
          (rem := 21) (i := 5) (u := 31) (blocked := 0x808b808bebff) (nu := 5)
          (by omega) hf_5 hav_5 hcan_5 ?_
        intro k_5 hkl hkle hkb hf_6 hbu_6 hav_6 hcan_6
        have hnb_6 : (0x808b808bebff ||| forb6 31) = 0x8000808be88bebff := by decide
        rw [hnb_6] at hbu_6 hav_6
        interval_cases k_5
        · have hv_6 : (31 ^^^ (1 <<< 0)) = 30 := by decide
          rw [hv_6] at hf_6
          have hnu_6 : (if Nat.beq 0 5 then 5 + 1 else 5) = 5 := by decide
          rw [hnu_6] at hcan_6
          exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
            (rem := 21) (i := 6) (u := 30) (blocked := 0x8000808be88bebff) (remE := 18) (remO := 18) (nu := 5)
            (by omega) hf_6 hbu_6 hav_6 hcan_6
            (by decide) (by decide) (by decide) chunk_30
        · have hv_6 : (31 ^^^ (1 <<< 1)) = 29 := by decide
          rw [hv_6] at hf_6
          have hnu_6 : (if Nat.beq 1 5 then 5 + 1 else 5) = 5 := by decide
          rw [hnu_6] at hcan_6
          refine step_refutes f trans hlt htrans_lt htrans_eq hapart
            (rem := 20) (i := 6) (u := 29) (blocked := 0x8000808be88bebff) (nu := 5)
            (by omega) hf_6 hav_6 hcan_6 ?_
          intro k_6 hkl hkle hkb hf_7 hbu_7 hav_7 hcan_7
          have hnb_7 : (0x8000808be88bebff ||| forb6 29) = 0xa000808bfaabebff := by decide
          rw [hnb_7] at hbu_7 hav_7
          interval_cases k_6
          · have hv_7 : (29 ^^^ (1 <<< 0)) = 28 := by decide
            rw [hv_7] at hf_7
            have hnu_7 : (if Nat.beq 0 5 then 5 + 1 else 5) = 5 := by decide
            rw [hnu_7] at hcan_7
            exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
              (rem := 20) (i := 7) (u := 28) (blocked := 0xa000808bfaabebff) (remE := 18) (remO := 14) (nu := 5)
              (by omega) hf_7 hbu_7 hav_7 hcan_7
              (by decide) (by decide) (by decide) chunk_31
          · exact absurd hkb (by decide)
          · have hv_7 : (29 ^^^ (1 <<< 2)) = 25 := by decide
            rw [hv_7] at hf_7
            have hnu_7 : (if Nat.beq 2 5 then 5 + 1 else 5) = 5 := by decide
            rw [hnu_7] at hcan_7
            exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
              (rem := 20) (i := 7) (u := 25) (blocked := 0xa000808bfaabebff) (remE := 18) (remO := 14) (nu := 5)
              (by omega) hf_7 hbu_7 hav_7 hcan_7
              (by decide) (by decide) (by decide) chunk_32
          · have hv_7 : (29 ^^^ (1 <<< 3)) = 21 := by decide
            rw [hv_7] at hf_7
            have hnu_7 : (if Nat.beq 3 5 then 5 + 1 else 5) = 5 := by decide
            rw [hnu_7] at hcan_7
            exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
              (rem := 20) (i := 7) (u := 21) (blocked := 0xa000808bfaabebff) (remE := 18) (remO := 14) (nu := 5)
              (by omega) hf_7 hbu_7 hav_7 hcan_7
              (by decide) (by decide) (by decide) chunk_33
          · exact absurd hkb (by decide)
          · have hv_7 : (29 ^^^ (1 <<< 5)) = 61 := by decide
            rw [hv_7] at hf_7
            have hnu_7 : (if Nat.beq 5 5 then 5 + 1 else 5) = 6 := by decide
            rw [hnu_7] at hcan_7
            exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
              (rem := 20) (i := 7) (u := 61) (blocked := 0xa000808bfaabebff) (remE := 18) (remO := 14) (nu := 6)
              (by omega) hf_7 hbu_7 hav_7 hcan_7
              (by decide) (by decide) (by decide) chunk_34
        · have hv_6 : (31 ^^^ (1 <<< 2)) = 27 := by decide
          rw [hv_6] at hf_6
          have hnu_6 : (if Nat.beq 2 5 then 5 + 1 else 5) = 5 := by decide
          rw [hnu_6] at hcan_6
          refine step_refutes f trans hlt htrans_lt htrans_eq hapart
            (rem := 20) (i := 6) (u := 27) (blocked := 0x8000808be88bebff) (nu := 5)
            (by omega) hf_6 hav_6 hcan_6 ?_
          intro k_6 hkl hkle hkb hf_7 hbu_7 hav_7 hcan_7
          have hnb_7 : (0x8000808be88bebff ||| forb6 27) = 0x8800808bee8bebff := by decide
          rw [hnb_7] at hbu_7 hav_7
          interval_cases k_6
          · have hv_7 : (27 ^^^ (1 <<< 0)) = 26 := by decide
            rw [hv_7] at hf_7
            have hnu_7 : (if Nat.beq 0 5 then 5 + 1 else 5) = 5 := by decide
            rw [hnu_7] at hcan_7
            exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
              (rem := 20) (i := 7) (u := 26) (blocked := 0x8800808bee8bebff) (remE := 18) (remO := 15) (nu := 5)
              (by omega) hf_7 hbu_7 hav_7 hcan_7
              (by decide) (by decide) (by decide) chunk_35
          · have hv_7 : (27 ^^^ (1 <<< 1)) = 25 := by decide
            rw [hv_7] at hf_7
            have hnu_7 : (if Nat.beq 1 5 then 5 + 1 else 5) = 5 := by decide
            rw [hnu_7] at hcan_7
            exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
              (rem := 20) (i := 7) (u := 25) (blocked := 0x8800808bee8bebff) (remE := 18) (remO := 15) (nu := 5)
              (by omega) hf_7 hbu_7 hav_7 hcan_7
              (by decide) (by decide) (by decide) chunk_36
          · exact absurd hkb (by decide)
          · exact absurd hkb (by decide)
          · exact absurd hkb (by decide)
          · have hv_7 : (27 ^^^ (1 <<< 5)) = 59 := by decide
            rw [hv_7] at hf_7
            have hnu_7 : (if Nat.beq 5 5 then 5 + 1 else 5) = 6 := by decide
            rw [hnu_7] at hcan_7
            exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
              (rem := 20) (i := 7) (u := 59) (blocked := 0x8800808bee8bebff) (remE := 18) (remO := 15) (nu := 6)
              (by omega) hf_7 hbu_7 hav_7 hcan_7
              (by decide) (by decide) (by decide) chunk_37
        · exact absurd hkb (by decide)
        · exact absurd hkb (by decide)
        · have hv_6 : (31 ^^^ (1 <<< 5)) = 63 := by decide
          rw [hv_6] at hf_6
          have hnu_6 : (if Nat.beq 5 5 then 5 + 1 else 5) = 6 := by decide
          rw [hnu_6] at hcan_6
          refine step_refutes f trans hlt htrans_lt htrans_eq hapart
            (rem := 20) (i := 6) (u := 63) (blocked := 0x8000808be88bebff) (nu := 6)
            (by omega) hf_6 hav_6 hcan_6 ?_
          intro k_6 hkl hkle hkb hf_7 hbu_7 hav_7 hcan_7
          have hnb_7 : (0x8000808be88bebff ||| forb6 63) = 0xe880808be88bebff := by decide
          rw [hnb_7] at hbu_7 hav_7
          interval_cases k_6
          · have hv_7 : (63 ^^^ (1 <<< 0)) = 62 := by decide
            rw [hv_7] at hf_7
            have hnu_7 : (if Nat.beq 0 6 then 6 + 1 else 6) = 6 := by decide
            rw [hnu_7] at hcan_7
            exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
              (rem := 20) (i := 7) (u := 62) (blocked := 0xe880808be88bebff) (remE := 18) (remO := 14) (nu := 6)
              (by omega) hf_7 hbu_7 hav_7 hcan_7
              (by decide) (by decide) (by decide) chunk_38
          · have hv_7 : (63 ^^^ (1 <<< 1)) = 61 := by decide
            rw [hv_7] at hf_7
            have hnu_7 : (if Nat.beq 1 6 then 6 + 1 else 6) = 6 := by decide
            rw [hnu_7] at hcan_7
            exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
              (rem := 20) (i := 7) (u := 61) (blocked := 0xe880808be88bebff) (remE := 18) (remO := 14) (nu := 6)
              (by omega) hf_7 hbu_7 hav_7 hcan_7
              (by decide) (by decide) (by decide) chunk_39
          · have hv_7 : (63 ^^^ (1 <<< 2)) = 59 := by decide
            rw [hv_7] at hf_7
            have hnu_7 : (if Nat.beq 2 6 then 6 + 1 else 6) = 6 := by decide
            rw [hnu_7] at hcan_7
            exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
              (rem := 20) (i := 7) (u := 59) (blocked := 0xe880808be88bebff) (remE := 18) (remO := 14) (nu := 6)
              (by omega) hf_7 hbu_7 hav_7 hcan_7
              (by decide) (by decide) (by decide) chunk_40
          · have hv_7 : (63 ^^^ (1 <<< 3)) = 55 := by decide
            rw [hv_7] at hf_7
            have hnu_7 : (if Nat.beq 3 6 then 6 + 1 else 6) = 6 := by decide
            rw [hnu_7] at hcan_7
            exact checkFlat_leaf_refutes f trans hlt hinj htrans_lt htrans_eq hapart
              (rem := 20) (i := 7) (u := 55) (blocked := 0xe880808be88bebff) (remE := 18) (remO := 14) (nu := 6)
              (by omega) hf_7 hbu_7 hav_7 hcan_7
              (by decide) (by decide) (by decide) chunk_41
          · exact absurd hkb (by decide)
          · exact absurd hkb (by decide)

end LeapsInBounds.Proofs.SnakeSixUpper
