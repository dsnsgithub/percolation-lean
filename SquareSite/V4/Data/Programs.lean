import SquareSite.V4.Data.WForms
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
open Packed

noncomputable def allP : Nat → Program
  | 0 => P0
  | 1 => P1
  | 2 => P2
  | 3 => P3
  | 4 => P4
  | 5 => P5
  | 6 => P6
  | 7 => P7
  | 8 => P8
  | 9 => P9
  | 10 => P10
  | 11 => P11
  | 12 => P12
  | 13 => P13
  | 14 => P14
  | 15 => P15
  | 16 => P16
  | 17 => P17
  | 18 => P18
  | 19 => P19
  | 20 => P20
  | 21 => P21
  | 22 => P22
  | 23 => P23
  | 24 => P24
  | 25 => P25
  | 26 => P26
  | 27 => P27
  | 28 => P28
  | 29 => P29
  | 30 => P30
  | 31 => P31
  | 32 => P32
  | 33 => P33
  | 34 => P34
  | 35 => P35
  | 36 => P36
  | 37 => P37
  | 38 => P38
  | 39 => P39
  | 40 => P40
  | 41 => P41
  | 42 => P42
  | 43 => P43
  | 44 => P44
  | 45 => P45
  | 46 => P46
  | 47 => P47
  | 48 => P48
  | 49 => P49
  | 50 => P50
  | 51 => P51
  | 52 => P52
  | 53 => P53
  | 54 => P54
  | 55 => P55
  | 56 => P56
  | 57 => P57
  | 58 => P58
  | 59 => P59
  | 60 => P60
  | 61 => P61
  | 62 => P62
  | 63 => P63
  | 64 => P64
  | 65 => P65
  | 66 => P66
  | 67 => P67
  | 68 => P68
  | 69 => P69
  | 70 => P70
  | 71 => P71
  | 72 => P72
  | 73 => P73
  | 74 => P74
  | 75 => P75
  | 76 => P76
  | 77 => P77
  | 78 => P78
  | 79 => P79
  | 80 => P80
  | 81 => P81
  | 82 => P82
  | 83 => P83
  | 84 => P84
  | 85 => P85
  | 86 => P86
  | 87 => P87
  | 88 => P88
  | 89 => P89
  | 90 => P90
  | 91 => P91
  | 92 => P92
  | 93 => P93
  | 94 => P94
  | 95 => P95
  | 96 => P96
  | 97 => P97
  | 98 => P98
  | 99 => P99
  | 100 => P100
  | 101 => P101
  | 102 => P102
  | 103 => P103
  | 104 => P104
  | 105 => P105
  | 106 => P106
  | 107 => P107
  | 108 => P108
  | 109 => P109
  | 110 => P110
  | 111 => P111
  | 112 => P112
  | 113 => P113
  | 114 => P114
  | _ => P115

noncomputable def allM : Nat → Mat
  | 0 => M0
  | 1 => M1
  | 2 => M2
  | 3 => M3
  | 4 => M4
  | 5 => M5
  | 6 => M6
  | 7 => M7
  | 8 => M8
  | 9 => M9
  | 10 => M10
  | 11 => M11
  | 12 => M12
  | 13 => M13
  | 14 => M14
  | 15 => M15
  | 16 => M16
  | 17 => M17
  | 18 => M18
  | 19 => M19
  | 20 => M20
  | 21 => M21
  | 22 => M22
  | 23 => M23
  | 24 => M24
  | 25 => M25
  | 26 => M26
  | 27 => M27
  | 28 => M28
  | 29 => M29
  | 30 => M30
  | 31 => M31
  | 32 => M32
  | 33 => M33
  | 34 => M34
  | 35 => M35
  | 36 => M36
  | 37 => M37
  | 38 => M38
  | 39 => M39
  | 40 => M40
  | 41 => M41
  | 42 => M42
  | 43 => M43
  | 44 => M44
  | 45 => M45
  | 46 => M46
  | 47 => M47
  | 48 => M48
  | 49 => M49
  | 50 => M50
  | 51 => M51
  | 52 => M52
  | 53 => M53
  | 54 => M54
  | 55 => M55
  | 56 => M56
  | 57 => M57
  | 58 => M58
  | 59 => M59
  | 60 => M60
  | 61 => M61
  | 62 => M62
  | 63 => M63
  | 64 => M64
  | 65 => M65
  | 66 => M66
  | 67 => M67
  | 68 => M68
  | 69 => M69
  | 70 => M70
  | 71 => M71
  | 72 => M72
  | 73 => M73
  | 74 => M74
  | 75 => M75
  | 76 => M76
  | 77 => M77
  | 78 => M78
  | 79 => M79
  | 80 => M80
  | 81 => M81
  | 82 => M82
  | 83 => M83
  | 84 => M84
  | 85 => M85
  | 86 => M86
  | 87 => M87
  | 88 => M88
  | 89 => M89
  | 90 => M90
  | 91 => M91
  | 92 => M92
  | 93 => M93
  | 94 => M94
  | 95 => M95
  | 96 => M96
  | 97 => M97
  | 98 => M98
  | 99 => M99
  | 100 => M100
  | 101 => M101
  | 102 => M102
  | 103 => M103
  | 104 => M104
  | 105 => M105
  | 106 => M106
  | 107 => M107
  | 108 => M108
  | 109 => M109
  | 110 => M110
  | 111 => M111
  | 112 => M112
  | 113 => M113
  | 114 => M114
  | _ => M115

theorem allP_ok (i : Nat) : allP i = evalM (allM i) := by
  unfold allP allM
  split
  · exact p0_ok
  · exact p1_ok
  · exact p2_ok
  · exact p3_ok
  · exact p4_ok
  · exact p5_ok
  · exact p6_ok
  · exact p7_ok
  · exact p8_ok
  · exact p9_ok
  · exact p10_ok
  · exact p11_ok
  · exact p12_ok
  · exact p13_ok
  · exact p14_ok
  · exact p15_ok
  · exact p16_ok
  · exact p17_ok
  · exact p18_ok
  · exact p19_ok
  · exact p20_ok
  · exact p21_ok
  · exact p22_ok
  · exact p23_ok
  · exact p24_ok
  · exact p25_ok
  · exact p26_ok
  · exact p27_ok
  · exact p28_ok
  · exact p29_ok
  · exact p30_ok
  · exact p31_ok
  · exact p32_ok
  · exact p33_ok
  · exact p34_ok
  · exact p35_ok
  · exact p36_ok
  · exact p37_ok
  · exact p38_ok
  · exact p39_ok
  · exact p40_ok
  · exact p41_ok
  · exact p42_ok
  · exact p43_ok
  · exact p44_ok
  · exact p45_ok
  · exact p46_ok
  · exact p47_ok
  · exact p48_ok
  · exact p49_ok
  · exact p50_ok
  · exact p51_ok
  · exact p52_ok
  · exact p53_ok
  · exact p54_ok
  · exact p55_ok
  · exact p56_ok
  · exact p57_ok
  · exact p58_ok
  · exact p59_ok
  · exact p60_ok
  · exact p61_ok
  · exact p62_ok
  · exact p63_ok
  · exact p64_ok
  · exact p65_ok
  · exact p66_ok
  · exact p67_ok
  · exact p68_ok
  · exact p69_ok
  · exact p70_ok
  · exact p71_ok
  · exact p72_ok
  · exact p73_ok
  · exact p74_ok
  · exact p75_ok
  · exact p76_ok
  · exact p77_ok
  · exact p78_ok
  · exact p79_ok
  · exact p80_ok
  · exact p81_ok
  · exact p82_ok
  · exact p83_ok
  · exact p84_ok
  · exact p85_ok
  · exact p86_ok
  · exact p87_ok
  · exact p88_ok
  · exact p89_ok
  · exact p90_ok
  · exact p91_ok
  · exact p92_ok
  · exact p93_ok
  · exact p94_ok
  · exact p95_ok
  · exact p96_ok
  · exact p97_ok
  · exact p98_ok
  · exact p99_ok
  · exact p100_ok
  · exact p101_ok
  · exact p102_ok
  · exact p103_ok
  · exact p104_ok
  · exact p105_ok
  · exact p106_ok
  · exact p107_ok
  · exact p108_ok
  · exact p109_ok
  · exact p110_ok
  · exact p111_ok
  · exact p112_ok
  · exact p113_ok
  · exact p114_ok
  · exact p115_ok

end V4.Data
#print axioms V4.Data.allP_ok

