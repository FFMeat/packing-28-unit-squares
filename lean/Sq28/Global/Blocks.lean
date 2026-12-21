import Sq28.Global.Rack

namespace Sq28.Global

set_option maxHeartbeats 15000000
set_option maxRecDepth 16000

private theorem block00 : Covers 0 36 :=
  range_cover 0 36 [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 28, 32, 36] (by decide) (by decide +kernel)

private theorem block01 : Covers 36 176 :=
  range_cover 36 176 [40, 44, 48, 52, 56, 64, 72, 80, 88, 96, 112, 128, 144, 160, 176] (by decide) (by decide +kernel)

private theorem block02 : Covers 176 444 :=
  range_cover 176 444 [192, 224, 256, 288, 320, 352, 368, 384, 400, 408, 416, 424, 432, 440, 444] (by decide) (by decide +kernel)

private theorem block03 : Covers 444 488 :=
  range_cover 444 488 [448, 452, 456, 460, 464, 468, 472, 474, 476, 478, 480, 482, 484, 486, 488] (by decide) (by decide +kernel)

private theorem block04 : Covers 488 511 :=
  range_cover 488 511 [490, 492, 494, 496, 498, 500, 502, 504, 505, 506, 507, 508, 509, 510, 511] (by decide) (by decide +kernel)

private theorem block05 : Covers 511 526 :=
  range_cover 511 526 [512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526] (by decide) (by decide +kernel)

private theorem block06 : Covers 526 541 :=
  range_cover 526 541 [527, 528, 529, 530, 531, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541] (by decide) (by decide +kernel)

private theorem block07 : Covers 541 570 :=
  range_cover 541 570 [542, 544, 546, 548, 550, 552, 554, 556, 558, 560, 562, 564, 566, 568, 570] (by decide) (by decide +kernel)

private theorem block08 : Covers 570 640 :=
  range_cover 570 640 [572, 574, 576, 580, 584, 588, 592, 596, 600, 604, 608, 616, 624, 632, 640] (by decide) (by decide +kernel)

private theorem block09 : Covers 640 724 :=
  range_cover 640 724 [648, 656, 664, 672, 680, 688, 692, 696, 700, 704, 708, 712, 716, 720, 724] (by decide) (by decide +kernel)

private theorem block10 : Covers 724 774 :=
  range_cover 724 774 [728, 732, 736, 740, 744, 748, 752, 756, 760, 764, 766, 768, 770, 772, 774] (by decide) (by decide +kernel)

private theorem block11 : Covers 774 804 :=
  range_cover 774 804 [776, 778, 780, 782, 784, 786, 788, 790, 792, 794, 796, 798, 800, 802, 804] (by decide) (by decide +kernel)

private theorem block12 : Covers 804 834 :=
  range_cover 804 834 [806, 808, 810, 812, 814, 816, 818, 820, 822, 824, 826, 828, 830, 832, 834] (by decide) (by decide +kernel)

private theorem block13 : Covers 834 864 :=
  range_cover 834 864 [836, 838, 840, 842, 844, 846, 848, 850, 852, 854, 856, 858, 860, 862, 864] (by decide) (by decide +kernel)

private theorem block14 : Covers 864 894 :=
  range_cover 864 894 [866, 868, 870, 872, 874, 876, 878, 880, 882, 884, 886, 888, 890, 892, 894] (by decide) (by decide +kernel)

private theorem block15 : Covers 894 924 :=
  range_cover 894 924 [896, 898, 900, 902, 904, 906, 908, 910, 912, 914, 916, 918, 920, 922, 924] (by decide) (by decide +kernel)

private theorem block16 : Covers 924 972 :=
  range_cover 924 972 [926, 928, 930, 932, 934, 936, 940, 944, 948, 952, 956, 960, 964, 968, 972] (by decide) (by decide +kernel)

private theorem block17 : Covers 972 1048 :=
  range_cover 972 1048 [976, 980, 984, 988, 992, 996, 1000, 1004, 1008, 1012, 1016, 1024, 1032, 1040, 1048] (by decide) (by decide +kernel)

private theorem block18 : Covers 1048 1140 :=
  range_cover 1048 1140 [1056, 1064, 1072, 1080, 1088, 1096, 1104, 1112, 1116, 1120, 1124, 1128, 1132, 1136, 1140] (by decide) (by decide +kernel)

private theorem block19 : Covers 1140 1176 :=
  range_cover 1140 1176 [1144, 1148, 1152, 1154, 1156, 1158, 1160, 1162, 1164, 1166, 1168, 1170, 1172, 1174, 1176] (by decide) (by decide +kernel)

private theorem block20 : Covers 1176 1199 :=
  range_cover 1176 1199 [1178, 1180, 1182, 1184, 1186, 1188, 1190, 1192, 1193, 1194, 1195, 1196, 1197, 1198, 1199] (by decide) (by decide +kernel)

private theorem block21 : Covers 1199 1214 :=
  range_cover 1199 1214 [1200, 1201, 1202, 1203, 1204, 1205, 1206, 1207, 1208, 1209, 1210, 1211, 1212, 1213, 1214] (by decide) (by decide +kernel)

private theorem block22 : Covers 1214 1229 :=
  range_cover 1214 1229 [1215, 1216, 1217, 1218, 1219, 1220, 1221, 1222, 1223, 1224, 1225, 1226, 1227, 1228, 1229] (by decide) (by decide +kernel)

private theorem block23 : Covers 1229 1250 :=
  range_cover 1229 1250 [1230, 1231, 1232, 1233, 1234, 1235, 1236, 1237, 1238, 1240, 1242, 1244, 1246, 1248, 1250] (by decide) (by decide +kernel)

private theorem block24 : Covers 1250 1280 :=
  range_cover 1250 1280 [1252, 1254, 1256, 1258, 1260, 1262, 1264, 1266, 1268, 1270, 1272, 1274, 1276, 1278, 1280] (by decide) (by decide +kernel)

private theorem block25 : Covers 1280 1352 :=
  range_cover 1280 1352 [1284, 1288, 1292, 1296, 1300, 1304, 1308, 1312, 1316, 1320, 1324, 1328, 1336, 1344, 1352] (by decide) (by decide +kernel)

private theorem block26 : Covers 1352 1632 :=
  range_cover 1352 1632 [1360, 1368, 1376, 1384, 1392, 1408, 1424, 1440, 1456, 1472, 1504, 1536, 1568, 1600, 1632] (by decide) (by decide +kernel)

private theorem block27 : Covers 1632 1888 :=
  range_cover 1632 1888 [1664, 1696, 1728, 1744, 1760, 1776, 1792, 1808, 1824, 1840, 1856, 1864, 1872, 1880, 1888] (by decide) (by decide +kernel)

private theorem block28 : Covers 1888 1976 :=
  range_cover 1888 1976 [1896, 1904, 1912, 1920, 1928, 1936, 1944, 1948, 1952, 1956, 1960, 1964, 1968, 1972, 1976] (by decide) (by decide +kernel)

private theorem block29 : Covers 1976 2020 :=
  range_cover 1976 2020 [1980, 1984, 1988, 1992, 1996, 2000, 2004, 2006, 2008, 2010, 2012, 2014, 2016, 2018, 2020] (by decide) (by decide +kernel)

private theorem block30 : Covers 2020 2048 :=
  range_cover 2020 2048 [2022, 2024, 2026, 2028, 2030, 2032, 2034, 2036, 2038, 2040, 2042, 2043, 2044, 2046, 2048] (by decide) (by decide +kernel)

theorem tangent_cover : Covers 0 2048 :=
  (combine (combine (combine (combine
    (combine block00 block01)
    (combine block02 block03)) (combine
    (combine block04 block05)
    (combine block06 block07))) (combine (combine
    (combine block08 block09)
    (combine block10 block11)) (combine
    (combine block12 block13)
    (combine block14 block15)))) (combine (combine (combine
    (combine block16 block17)
    (combine block18 block19)) (combine
    (combine block20 block21)
    (combine block22 block23))) (combine (combine
    (combine block24 block25)
    (combine block26 block27)) (combine
    (combine block28 block29) block30))))

end Sq28.Global
