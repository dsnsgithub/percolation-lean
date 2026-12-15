import SquareSite.V4.Data.Layer0
import SquareSite.V4.Data.Layer1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Data
open V4.Packed
#table V4.Data.dc0 "dc0" 11
#plan V4.Data.dr0_0 "dr0_0"
#table V4.Data.do0 "do0" 11
#plan V4.Data.dr0_1 "dr0_1"
#kernel_true V4.Data.ds0 : plusAll (atC dc0) (atC do0) dy0.counts 10 144
#kernel_true V4.Data.da0_0P : (full dr0_0 525117 761287).ok
#kernel_true V4.Data.da0_0C0 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 0 80
#kernel_true V4.Data.da0_0C80 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 80 80
#kernel_true V4.Data.da0_0C160 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 160 80
#kernel_true V4.Data.da0_0C240 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 240 80
#kernel_true V4.Data.da0_0C320 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 320 80
#kernel_true V4.Data.da0_0C400 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 400 80
#kernel_true V4.Data.da0_0C480 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 480 80
#kernel_true V4.Data.da0_0C560 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 560 80
#kernel_true V4.Data.da0_0C640 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 640 35
#kernel_true V4.Data.da0_0C675 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 675 40
#kernel_true V4.Data.da0_0C715 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 715 40
#kernel_true V4.Data.da0_0C755 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 755 40
#kernel_true V4.Data.da0_0C795 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 795 40
#kernel_true V4.Data.da0_0C835 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 835 40
#kernel_true V4.Data.da0_0C875 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 875 40
#kernel_true V4.Data.da0_0C915 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 915 40
#kernel_true V4.Data.da0_0C955 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 955 40
#kernel_true V4.Data.da0_0C995 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 995 40
#kernel_true V4.Data.da0_0C1035 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 1035 40
#kernel_true V4.Data.da0_0C1075 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 1075 40
#kernel_true V4.Data.da0_0C1115 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 1115 40
#kernel_true V4.Data.da0_0C1155 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 1155 40
#kernel_true V4.Data.da0_0C1195 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 1195 40
#kernel_true V4.Data.da0_0C1235 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 1235 40
#kernel_true V4.Data.da0_0C1275 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 1275 40
#kernel_true V4.Data.da0_0C1315 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 1315 40
#kernel_true V4.Data.da0_0C1355 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 1355 40
#kernel_true V4.Data.da0_0C1395 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 1395 40
#kernel_true V4.Data.da0_0C1435 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 1435 40
#kernel_true V4.Data.da0_0C1475 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 1475 40
#kernel_true V4.Data.da0_0C1515 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 1515 40
#kernel_true V4.Data.da0_0C1555 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 1555 40
#kernel_true V4.Data.da0_0C1595 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 1595 40
#kernel_true V4.Data.da0_0C1635 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 1635 40
#kernel_true V4.Data.da0_0C1675 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 1675 40
#kernel_true V4.Data.da0_0C1715 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 1715 40
#kernel_true V4.Data.da0_0C1755 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 1755 40
#kernel_true V4.Data.da0_0C1795 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 1795 40
#kernel_true V4.Data.da0_0C1835 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 1835 40
#kernel_true V4.Data.da0_0C1875 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 1875 40
#kernel_true V4.Data.da0_0C1915 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 1915 40
#kernel_true V4.Data.da0_0C1955 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 1955 40
#kernel_true V4.Data.da0_0C1995 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 1995 40
#kernel_true V4.Data.da0_0C2035 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 2035 40
#kernel_true V4.Data.da0_0C2075 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 2075 40
#kernel_true V4.Data.da0_0C2115 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 2115 40
#kernel_true V4.Data.da0_0C2155 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 2155 40
#kernel_true V4.Data.da0_0C2195 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 2195 40
#kernel_true V4.Data.da0_0C2235 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 2235 40
#kernel_true V4.Data.da0_0C2275 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 2275 40
#kernel_true V4.Data.da0_0C2315 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 2315 40
#kernel_true V4.Data.da0_0C2355 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 2355 40
#kernel_true V4.Data.da0_0C2395 : batch (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 2395 8
theorem V4.Data.da0_0 : Checked (full dr0_0 525117 761287) (dy1.key) (linkKey dy0 15727040 10 false (atC dc0)) 2403 := ⟨V4.Data.da0_0P,(join (join (join (join (join (verified V4.Data.da0_0C0) (join (verified V4.Data.da0_0C80) (verified V4.Data.da0_0C160))) (join (verified V4.Data.da0_0C240) (join (verified V4.Data.da0_0C320) (verified V4.Data.da0_0C400)))) (join (join (verified V4.Data.da0_0C480) (join (verified V4.Data.da0_0C560) (verified V4.Data.da0_0C640))) (join (join (verified V4.Data.da0_0C675) (verified V4.Data.da0_0C715)) (join (verified V4.Data.da0_0C755) (verified V4.Data.da0_0C795))))) (join (join (join (verified V4.Data.da0_0C835) (join (verified V4.Data.da0_0C875) (verified V4.Data.da0_0C915))) (join (verified V4.Data.da0_0C955) (join (verified V4.Data.da0_0C995) (verified V4.Data.da0_0C1035)))) (join (join (verified V4.Data.da0_0C1075) (join (verified V4.Data.da0_0C1115) (verified V4.Data.da0_0C1155))) (join (join (verified V4.Data.da0_0C1195) (verified V4.Data.da0_0C1235)) (join (verified V4.Data.da0_0C1275) (verified V4.Data.da0_0C1315)))))) (join (join (join (join (verified V4.Data.da0_0C1355) (join (verified V4.Data.da0_0C1395) (verified V4.Data.da0_0C1435))) (join (verified V4.Data.da0_0C1475) (join (verified V4.Data.da0_0C1515) (verified V4.Data.da0_0C1555)))) (join (join (verified V4.Data.da0_0C1595) (join (verified V4.Data.da0_0C1635) (verified V4.Data.da0_0C1675))) (join (join (verified V4.Data.da0_0C1715) (verified V4.Data.da0_0C1755)) (join (verified V4.Data.da0_0C1795) (verified V4.Data.da0_0C1835))))) (join (join (join (verified V4.Data.da0_0C1875) (join (verified V4.Data.da0_0C1915) (verified V4.Data.da0_0C1955))) (join (join (verified V4.Data.da0_0C1995) (verified V4.Data.da0_0C2035)) (join (verified V4.Data.da0_0C2075) (verified V4.Data.da0_0C2115)))) (join (join (verified V4.Data.da0_0C2155) (join (verified V4.Data.da0_0C2195) (verified V4.Data.da0_0C2235))) (join (join (verified V4.Data.da0_0C2275) (verified V4.Data.da0_0C2315)) (join (verified V4.Data.da0_0C2355) (verified V4.Data.da0_0C2395)))))))⟩
#kernel_true V4.Data.da0_1P : (full dr0_1 525117 761287).ok
#kernel_true V4.Data.da0_1C0 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 0 80
#kernel_true V4.Data.da0_1C80 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 80 80
#kernel_true V4.Data.da0_1C160 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 160 80
#kernel_true V4.Data.da0_1C240 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 240 80
#kernel_true V4.Data.da0_1C320 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 320 80
#kernel_true V4.Data.da0_1C400 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 400 80
#kernel_true V4.Data.da0_1C480 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 480 80
#kernel_true V4.Data.da0_1C560 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 560 80
#kernel_true V4.Data.da0_1C640 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 640 35
#kernel_true V4.Data.da0_1C675 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 675 40
#kernel_true V4.Data.da0_1C715 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 715 40
#kernel_true V4.Data.da0_1C755 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 755 40
#kernel_true V4.Data.da0_1C795 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 795 40
#kernel_true V4.Data.da0_1C835 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 835 40
#kernel_true V4.Data.da0_1C875 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 875 40
#kernel_true V4.Data.da0_1C915 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 915 40
#kernel_true V4.Data.da0_1C955 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 955 40
#kernel_true V4.Data.da0_1C995 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 995 40
#kernel_true V4.Data.da0_1C1035 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 1035 40
#kernel_true V4.Data.da0_1C1075 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 1075 40
#kernel_true V4.Data.da0_1C1115 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 1115 40
#kernel_true V4.Data.da0_1C1155 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 1155 40
#kernel_true V4.Data.da0_1C1195 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 1195 40
#kernel_true V4.Data.da0_1C1235 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 1235 40
#kernel_true V4.Data.da0_1C1275 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 1275 40
#kernel_true V4.Data.da0_1C1315 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 1315 40
#kernel_true V4.Data.da0_1C1355 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 1355 40
#kernel_true V4.Data.da0_1C1395 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 1395 40
#kernel_true V4.Data.da0_1C1435 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 1435 40
#kernel_true V4.Data.da0_1C1475 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 1475 40
#kernel_true V4.Data.da0_1C1515 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 1515 40
#kernel_true V4.Data.da0_1C1555 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 1555 40
#kernel_true V4.Data.da0_1C1595 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 1595 40
#kernel_true V4.Data.da0_1C1635 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 1635 40
#kernel_true V4.Data.da0_1C1675 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 1675 40
#kernel_true V4.Data.da0_1C1715 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 1715 40
#kernel_true V4.Data.da0_1C1755 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 1755 40
#kernel_true V4.Data.da0_1C1795 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 1795 40
#kernel_true V4.Data.da0_1C1835 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 1835 40
#kernel_true V4.Data.da0_1C1875 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 1875 40
#kernel_true V4.Data.da0_1C1915 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 1915 40
#kernel_true V4.Data.da0_1C1955 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 1955 40
#kernel_true V4.Data.da0_1C1995 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 1995 40
#kernel_true V4.Data.da0_1C2035 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 2035 40
#kernel_true V4.Data.da0_1C2075 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 2075 40
#kernel_true V4.Data.da0_1C2115 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 2115 40
#kernel_true V4.Data.da0_1C2155 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 2155 40
#kernel_true V4.Data.da0_1C2195 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 2195 40
#kernel_true V4.Data.da0_1C2235 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 2235 40
#kernel_true V4.Data.da0_1C2275 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 2275 40
#kernel_true V4.Data.da0_1C2315 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 2315 40
#kernel_true V4.Data.da0_1C2355 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 2355 40
#kernel_true V4.Data.da0_1C2395 : batch (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 2395 8
theorem V4.Data.da0_1 : Checked (full dr0_1 525117 761287) (dy1.key) (linkKey dy0 15727040 10 true (atC do0)) 2403 := ⟨V4.Data.da0_1P,(join (join (join (join (join (verified V4.Data.da0_1C0) (join (verified V4.Data.da0_1C80) (verified V4.Data.da0_1C160))) (join (verified V4.Data.da0_1C240) (join (verified V4.Data.da0_1C320) (verified V4.Data.da0_1C400)))) (join (join (verified V4.Data.da0_1C480) (join (verified V4.Data.da0_1C560) (verified V4.Data.da0_1C640))) (join (join (verified V4.Data.da0_1C675) (verified V4.Data.da0_1C715)) (join (verified V4.Data.da0_1C755) (verified V4.Data.da0_1C795))))) (join (join (join (verified V4.Data.da0_1C835) (join (verified V4.Data.da0_1C875) (verified V4.Data.da0_1C915))) (join (verified V4.Data.da0_1C955) (join (verified V4.Data.da0_1C995) (verified V4.Data.da0_1C1035)))) (join (join (verified V4.Data.da0_1C1075) (join (verified V4.Data.da0_1C1115) (verified V4.Data.da0_1C1155))) (join (join (verified V4.Data.da0_1C1195) (verified V4.Data.da0_1C1235)) (join (verified V4.Data.da0_1C1275) (verified V4.Data.da0_1C1315)))))) (join (join (join (join (verified V4.Data.da0_1C1355) (join (verified V4.Data.da0_1C1395) (verified V4.Data.da0_1C1435))) (join (verified V4.Data.da0_1C1475) (join (verified V4.Data.da0_1C1515) (verified V4.Data.da0_1C1555)))) (join (join (verified V4.Data.da0_1C1595) (join (verified V4.Data.da0_1C1635) (verified V4.Data.da0_1C1675))) (join (join (verified V4.Data.da0_1C1715) (verified V4.Data.da0_1C1755)) (join (verified V4.Data.da0_1C1795) (verified V4.Data.da0_1C1835))))) (join (join (join (verified V4.Data.da0_1C1875) (join (verified V4.Data.da0_1C1915) (verified V4.Data.da0_1C1955))) (join (join (verified V4.Data.da0_1C1995) (verified V4.Data.da0_1C2035)) (join (verified V4.Data.da0_1C2075) (verified V4.Data.da0_1C2115)))) (join (join (verified V4.Data.da0_1C2155) (join (verified V4.Data.da0_1C2195) (verified V4.Data.da0_1C2235))) (join (join (verified V4.Data.da0_1C2275) (verified V4.Data.da0_1C2315)) (join (verified V4.Data.da0_1C2355) (verified V4.Data.da0_1C2395)))))))⟩
theorem V4.Data.dok0 : StepOK dy0 dy1 15727040 10 (atC dc0) (atC do0) dr0_0 dr0_1 := ⟨da0_0,da0_1,ds0⟩

