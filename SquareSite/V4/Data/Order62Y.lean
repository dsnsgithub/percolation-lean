import SquareSite.V4.GroupRead
import SquareSite.V4.Data.Ids
import SquareSite.V4.Data.Tags62
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
open V4.Packed V4.Data
noncomputable def V4.Data.codes62 (j : Nat) : Tags := [tag1984,tag1985,tag1986,tag1987,tag1988,tag1989,tag1990,tag1991,tag1992,tag1993,tag1994,tag1995,tag1996,tag1997,tag1998,tag1999,tag2000,tag2001,tag2002,tag2003,tag2004,tag2005,tag2006,tag2007,tag2008,tag2009,tag2010,tag2011,tag2012,tag2013,tag2014,tag2015].getD j zeroTags
#kernel_true V4.Data.yr62x0 : oneGroup codes62 62 5 addresses V4.Data.seq 0
#kernel_true V4.Data.yr62x1 : oneGroup codes62 62 5 addresses V4.Data.seq 1
#kernel_true V4.Data.yr62x2 : oneGroup codes62 62 5 addresses V4.Data.seq 2
#kernel_true V4.Data.yr62x3 : oneGroup codes62 62 5 addresses V4.Data.seq 3
#kernel_true V4.Data.yr62x4 : oneGroup codes62 62 5 addresses V4.Data.seq 4
#kernel_true V4.Data.yr62x5 : oneGroup codes62 62 5 addresses V4.Data.seq 5
#kernel_true V4.Data.yr62x6 : oneGroup codes62 62 5 addresses V4.Data.seq 6
#kernel_true V4.Data.yr62x7 : oneGroup codes62 62 5 addresses V4.Data.seq 7
#kernel_true V4.Data.yr62x8 : oneGroup codes62 62 5 addresses V4.Data.seq 8
#kernel_true V4.Data.yr62x9 : oneGroup codes62 62 5 addresses V4.Data.seq 9
theorem V4.Data.y62g0 : inspectGroups codes62 62 5 addresses V4.Data.seq 1 = true := by
  rw [inspectGroups,yr62x0,inspectGroups]
  rfl
theorem V4.Data.y62g1 : inspectGroups codes62 62 5 addresses V4.Data.seq 2 = true := by
  rw [inspectGroups,yr62x1,y62g0]
  rfl
theorem V4.Data.y62g2 : inspectGroups codes62 62 5 addresses V4.Data.seq 3 = true := by
  rw [inspectGroups,yr62x2,y62g1]
  rfl
theorem V4.Data.y62g3 : inspectGroups codes62 62 5 addresses V4.Data.seq 4 = true := by
  rw [inspectGroups,yr62x3,y62g2]
  rfl
theorem V4.Data.y62g4 : inspectGroups codes62 62 5 addresses V4.Data.seq 5 = true := by
  rw [inspectGroups,yr62x4,y62g3]
  rfl
theorem V4.Data.y62g5 : inspectGroups codes62 62 5 addresses V4.Data.seq 6 = true := by
  rw [inspectGroups,yr62x5,y62g4]
  rfl
theorem V4.Data.y62g6 : inspectGroups codes62 62 5 addresses V4.Data.seq 7 = true := by
  rw [inspectGroups,yr62x6,y62g5]
  rfl
theorem V4.Data.y62g7 : inspectGroups codes62 62 5 addresses V4.Data.seq 8 = true := by
  rw [inspectGroups,yr62x7,y62g6]
  rfl
theorem V4.Data.y62g8 : inspectGroups codes62 62 5 addresses V4.Data.seq 9 = true := by
  rw [inspectGroups,yr62x8,y62g7]
  rfl
theorem V4.Data.y62g9 : inspectGroups codes62 62 5 addresses V4.Data.seq 10 = true := by
  rw [inspectGroups,yr62x9,y62g8]
  rfl

