import SquareSite.V4.Data.EdgeForms
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
open Packed

noncomputable def allH : Nat → EdgeProg
  | 0 => H0
  | 1 => H1
  | 2 => H2
  | 3 => H3
  | 4 => H4
  | 5 => H5
  | 6 => H6
  | 7 => H7
  | 8 => H8
  | 9 => H9
  | 10 => H10
  | 11 => H11
  | 12 => H12
  | 13 => H13
  | 14 => H14
  | 15 => H15
  | 16 => H16
  | 17 => H17
  | 18 => H18
  | 19 => H19
  | 20 => H20
  | 21 => H21
  | 22 => H22
  | 23 => H23
  | 24 => H24
  | 25 => H25
  | 26 => H26
  | 27 => H27
  | 28 => H28
  | 29 => H29
  | 30 => H30
  | 31 => H31
  | 32 => H32
  | 33 => H33
  | 34 => H34
  | 35 => H35
  | 36 => H36
  | 37 => H37
  | 38 => H38
  | 39 => H39
  | 40 => H40
  | 41 => H41
  | 42 => H42
  | 43 => H43
  | 44 => H44
  | 45 => H45
  | 46 => H46
  | 47 => H47
  | 48 => H48
  | 49 => H49
  | 50 => H50
  | 51 => H51
  | 52 => H52
  | 53 => H53
  | 54 => H54
  | 55 => H55
  | 56 => H56
  | _ => H57

noncomputable def allQ : Nat → Mat
  | 0 => Q0
  | 1 => Q1
  | 2 => Q2
  | 3 => Q3
  | 4 => Q4
  | 5 => Q5
  | 6 => Q6
  | 7 => Q7
  | 8 => Q8
  | 9 => Q9
  | 10 => Q10
  | 11 => Q11
  | 12 => Q12
  | 13 => Q13
  | 14 => Q14
  | 15 => Q15
  | 16 => Q16
  | 17 => Q17
  | 18 => Q18
  | 19 => Q19
  | 20 => Q20
  | 21 => Q21
  | 22 => Q22
  | 23 => Q23
  | 24 => Q24
  | 25 => Q25
  | 26 => Q26
  | 27 => Q27
  | 28 => Q28
  | 29 => Q29
  | 30 => Q30
  | 31 => Q31
  | 32 => Q32
  | 33 => Q33
  | 34 => Q34
  | 35 => Q35
  | 36 => Q36
  | 37 => Q37
  | 38 => Q38
  | 39 => Q39
  | 40 => Q40
  | 41 => Q41
  | 42 => Q42
  | 43 => Q43
  | 44 => Q44
  | 45 => Q45
  | 46 => Q46
  | 47 => Q47
  | 48 => Q48
  | 49 => Q49
  | 50 => Q50
  | 51 => Q51
  | 52 => Q52
  | 53 => Q53
  | 54 => Q54
  | 55 => Q55
  | 56 => Q56
  | _ => Q57

theorem allH_ok (i : Nat) : allH i = edgeM (allQ i) := by
  unfold allH allQ
  split
  · exact h0_ok
  · exact h1_ok
  · exact h2_ok
  · exact h3_ok
  · exact h4_ok
  · exact h5_ok
  · exact h6_ok
  · exact h7_ok
  · exact h8_ok
  · exact h9_ok
  · exact h10_ok
  · exact h11_ok
  · exact h12_ok
  · exact h13_ok
  · exact h14_ok
  · exact h15_ok
  · exact h16_ok
  · exact h17_ok
  · exact h18_ok
  · exact h19_ok
  · exact h20_ok
  · exact h21_ok
  · exact h22_ok
  · exact h23_ok
  · exact h24_ok
  · exact h25_ok
  · exact h26_ok
  · exact h27_ok
  · exact h28_ok
  · exact h29_ok
  · exact h30_ok
  · exact h31_ok
  · exact h32_ok
  · exact h33_ok
  · exact h34_ok
  · exact h35_ok
  · exact h36_ok
  · exact h37_ok
  · exact h38_ok
  · exact h39_ok
  · exact h40_ok
  · exact h41_ok
  · exact h42_ok
  · exact h43_ok
  · exact h44_ok
  · exact h45_ok
  · exact h46_ok
  · exact h47_ok
  · exact h48_ok
  · exact h49_ok
  · exact h50_ok
  · exact h51_ok
  · exact h52_ok
  · exact h53_ok
  · exact h54_ok
  · exact h55_ok
  · exact h56_ok
  · exact h57_ok

end V4.Data
#print axioms V4.Data.allH_ok

