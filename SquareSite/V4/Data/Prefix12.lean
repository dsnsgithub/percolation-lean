import SquareSite.V4.Data.Extend12S0
import SquareSite.V4.Data.Extend12S1
import SquareSite.V4.Data.Extend12S2
import SquareSite.V4.Data.Extend12S3
import SquareSite.V4.Data.Extend12S4
import SquareSite.V4.Data.Extend12S5
import SquareSite.V4.Data.Extend12S6
import SquareSite.V4.Data.Extend12S7
import SquareSite.V4.Data.Extend12S8
import SquareSite.V4.Data.Extend12S9
import SquareSite.V4.Data.Extend12S10
import SquareSite.V4.Data.Extend12S11
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
namespace V4.Data
end V4.Data
open V4.Net V4.Route V4.Front V4.Data
theorem V4.Data.start12r0 : allOf total12 1 = true := by
  rw [allOf,plain12r0,allOf]
  rfl
theorem V4.Data.start12r1 : allOf total12 2 = true := by
  rw [allOf,plain12r1,start12r0]
  rfl
theorem V4.Data.start12r2 : allOf total12 3 = true := by
  rw [allOf,plain12r2,start12r1]
  rfl
theorem V4.Data.start12r3 : allOf total12 4 = true := by
  rw [allOf,plain12r3,start12r2]
  rfl
theorem V4.Data.start12r4 : allOf total12 5 = true := by
  rw [allOf,plain12r4,start12r3]
  rfl
theorem V4.Data.start12r5 : allOf total12 6 = true := by
  rw [allOf,plain12r5,start12r4]
  rfl
theorem V4.Data.start12r6 : allOf total12 7 = true := by
  rw [allOf,plain12r6,start12r5]
  rfl
theorem V4.Data.start12r7 : allOf total12 8 = true := by
  rw [allOf,plain12r7,start12r6]
  rfl
theorem V4.Data.start12r8 : allOf total12 9 = true := by
  rw [allOf,plain12r8,start12r7]
  rfl
theorem V4.Data.start12r9 : allOf total12 10 = true := by
  rw [allOf,plain12r9,start12r8]
  rfl
theorem V4.Data.start12r10 : allOf total12 11 = true := by
  rw [allOf,plain12r10,start12r9]
  rfl
theorem V4.Data.start12r11 : allOf total12 12 = true := by
  rw [allOf,plain12r11,start12r10]
  rfl
#kernel_true V4.Data.included12P : (routing total12 nc12 12 pick12).ok
#kernel_true V4.Data.included12C0 : batch (routing total12 nc12 12 pick12) (nc12.v) (total12.v) 0 16
#kernel_true V4.Data.included12C16 : batch (routing total12 nc12 12 pick12) (nc12.v) (total12.v) 16 16
#kernel_true V4.Data.included12C32 : batch (routing total12 nc12 12 pick12) (nc12.v) (total12.v) 32 16
#kernel_true V4.Data.included12C48 : batch (routing total12 nc12 12 pick12) (nc12.v) (total12.v) 48 16
#kernel_true V4.Data.included12C64 : batch (routing total12 nc12 12 pick12) (nc12.v) (total12.v) 64 16
#kernel_true V4.Data.included12C80 : batch (routing total12 nc12 12 pick12) (nc12.v) (total12.v) 80 16
#kernel_true V4.Data.included12C96 : batch (routing total12 nc12 12 pick12) (nc12.v) (total12.v) 96 16
#kernel_true V4.Data.included12C112 : batch (routing total12 nc12 12 pick12) (nc12.v) (total12.v) 112 16
#kernel_true V4.Data.included12C128 : batch (routing total12 nc12 12 pick12) (nc12.v) (total12.v) 128 16
#kernel_true V4.Data.included12C144 : batch (routing total12 nc12 12 pick12) (nc12.v) (total12.v) 144 16
#kernel_true V4.Data.included12C160 : batch (routing total12 nc12 12 pick12) (nc12.v) (total12.v) 160 8
theorem V4.Data.included12 : Checked (routing total12 nc12 12 pick12) (nc12.v) (total12.v) 168 := ⟨V4.Data.included12P,(join (join (join (verified V4.Data.included12C0) (verified V4.Data.included12C16)) (join (verified V4.Data.included12C32) (join (verified V4.Data.included12C48) (verified V4.Data.included12C64)))) (join (join (verified V4.Data.included12C80) (join (verified V4.Data.included12C96) (verified V4.Data.included12C112))) (join (verified V4.Data.included12C128) (join (verified V4.Data.included12C144) (verified V4.Data.included12C160)))))⟩
