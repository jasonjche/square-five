module
public import SquareFive.Search
@[expose] public section
namespace SquareFive
set_option maxHeartbeats 100000000
set_option maxRecDepth 65536

-- Independent intervals keep kernel reduction within modest memory limits.
def Checked (start len : Nat) : Prop :=
  ∀ i : Nat, start ≤ i → i < start+len → block i = true

private theorem singletonBlock (i : Nat) (h : block i = true) : Checked i 1 := by
  intro j hl hr
  exact (show j=i by omega) ▸ h

private theorem joinBlocks (i m n : Nat) (a : Checked i m) (b : Checked (i+m) n) :
    Checked i (m+n) := by
  intro j hl hr
  by_cases h : j < i+m
  · exact a j hl h
  · exact b j (by omega) (by omega)

private theorem block_0 : block 0 = true := by decide +kernel
private theorem block_1 : block 1 = true := by decide +kernel
private theorem block_2 : block 2 = true := by decide +kernel
private theorem block_3 : block 3 = true := by decide +kernel
private theorem block_4 : block 4 = true := by decide +kernel
private theorem block_5 : block 5 = true := by decide +kernel
private theorem block_6 : block 6 = true := by decide +kernel
private theorem block_7 : block 7 = true := by decide +kernel
private theorem block_8 : block 8 = true := by decide +kernel
private theorem block_9 : block 9 = true := by decide +kernel
private theorem block_10 : block 10 = true := by decide +kernel
private theorem block_11 : block 11 = true := by decide +kernel
private theorem block_12 : block 12 = true := by decide +kernel
private theorem block_13 : block 13 = true := by decide +kernel
private theorem block_14 : block 14 = true := by decide +kernel
private theorem block_15 : block 15 = true := by decide +kernel
private theorem block_16 : block 16 = true := by decide +kernel
private theorem block_17 : block 17 = true := by decide +kernel
private theorem block_18 : block 18 = true := by decide +kernel
private theorem block_19 : block 19 = true := by decide +kernel
private theorem block_20 : block 20 = true := by decide +kernel
private theorem block_21 : block 21 = true := by decide +kernel
private theorem block_22 : block 22 = true := by decide +kernel
private theorem block_23 : block 23 = true := by decide +kernel
private theorem block_24 : block 24 = true := by decide +kernel
private theorem block_25 : block 25 = true := by decide +kernel
private theorem block_26 : block 26 = true := by decide +kernel
private theorem block_27 : block 27 = true := by decide +kernel
private theorem block_28 : block 28 = true := by decide +kernel
private theorem block_29 : block 29 = true := by decide +kernel
private theorem block_30 : block 30 = true := by decide +kernel
private theorem block_31 : block 31 = true := by decide +kernel
private theorem block_32 : block 32 = true := by decide +kernel
private theorem block_33 : block 33 = true := by decide +kernel
private theorem block_34 : block 34 = true := by decide +kernel
private theorem block_35 : block 35 = true := by decide +kernel
private theorem block_36 : block 36 = true := by decide +kernel
private theorem block_37 : block 37 = true := by decide +kernel
private theorem block_38 : block 38 = true := by decide +kernel
private theorem block_39 : block 39 = true := by decide +kernel
private theorem block_40 : block 40 = true := by decide +kernel
private theorem block_41 : block 41 = true := by decide +kernel
private theorem block_42 : block 42 = true := by decide +kernel
private theorem block_43 : block 43 = true := by decide +kernel
private theorem block_44 : block 44 = true := by decide +kernel
private theorem block_45 : block 45 = true := by decide +kernel
private theorem block_46 : block 46 = true := by decide +kernel
private theorem block_47 : block 47 = true := by decide +kernel
private theorem block_48 : block 48 = true := by decide +kernel
private theorem block_49 : block 49 = true := by decide +kernel
private theorem block_50 : block 50 = true := by decide +kernel
private theorem block_51 : block 51 = true := by decide +kernel
private theorem block_52 : block 52 = true := by decide +kernel
private theorem block_53 : block 53 = true := by decide +kernel
private theorem block_54 : block 54 = true := by decide +kernel
private theorem block_55 : block 55 = true := by decide +kernel
private theorem block_56 : block 56 = true := by decide +kernel
private theorem block_57 : block 57 = true := by decide +kernel
private theorem block_58 : block 58 = true := by decide +kernel
private theorem block_59 : block 59 = true := by decide +kernel
private theorem block_60 : block 60 = true := by decide +kernel
private theorem block_61 : block 61 = true := by decide +kernel
private theorem block_62 : block 62 = true := by decide +kernel
private theorem block_63 : block 63 = true := by decide +kernel
private theorem block_64 : block 64 = true := by decide +kernel
private theorem block_65 : block 65 = true := by decide +kernel
private theorem block_66 : block 66 = true := by decide +kernel

theorem allBlocks : Checked 0 67 :=
(joinBlocks 0 33 34
(joinBlocks 0 16 17
(joinBlocks 0 8 8
(joinBlocks 0 4 4
(joinBlocks 0 2 2
(joinBlocks 0 1 1
(singletonBlock 0 block_0)
(singletonBlock 1 block_1))
(joinBlocks 2 1 1
(singletonBlock 2 block_2)
(singletonBlock 3 block_3)))
(joinBlocks 4 2 2
(joinBlocks 4 1 1
(singletonBlock 4 block_4)
(singletonBlock 5 block_5))
(joinBlocks 6 1 1
(singletonBlock 6 block_6)
(singletonBlock 7 block_7))))
(joinBlocks 8 4 4
(joinBlocks 8 2 2
(joinBlocks 8 1 1
(singletonBlock 8 block_8)
(singletonBlock 9 block_9))
(joinBlocks 10 1 1
(singletonBlock 10 block_10)
(singletonBlock 11 block_11)))
(joinBlocks 12 2 2
(joinBlocks 12 1 1
(singletonBlock 12 block_12)
(singletonBlock 13 block_13))
(joinBlocks 14 1 1
(singletonBlock 14 block_14)
(singletonBlock 15 block_15)))))
(joinBlocks 16 8 9
(joinBlocks 16 4 4
(joinBlocks 16 2 2
(joinBlocks 16 1 1
(singletonBlock 16 block_16)
(singletonBlock 17 block_17))
(joinBlocks 18 1 1
(singletonBlock 18 block_18)
(singletonBlock 19 block_19)))
(joinBlocks 20 2 2
(joinBlocks 20 1 1
(singletonBlock 20 block_20)
(singletonBlock 21 block_21))
(joinBlocks 22 1 1
(singletonBlock 22 block_22)
(singletonBlock 23 block_23))))
(joinBlocks 24 4 5
(joinBlocks 24 2 2
(joinBlocks 24 1 1
(singletonBlock 24 block_24)
(singletonBlock 25 block_25))
(joinBlocks 26 1 1
(singletonBlock 26 block_26)
(singletonBlock 27 block_27)))
(joinBlocks 28 2 3
(joinBlocks 28 1 1
(singletonBlock 28 block_28)
(singletonBlock 29 block_29))
(joinBlocks 30 1 2
(singletonBlock 30 block_30)
(joinBlocks 31 1 1
(singletonBlock 31 block_31)
(singletonBlock 32 block_32)))))))
(joinBlocks 33 17 17
(joinBlocks 33 8 9
(joinBlocks 33 4 4
(joinBlocks 33 2 2
(joinBlocks 33 1 1
(singletonBlock 33 block_33)
(singletonBlock 34 block_34))
(joinBlocks 35 1 1
(singletonBlock 35 block_35)
(singletonBlock 36 block_36)))
(joinBlocks 37 2 2
(joinBlocks 37 1 1
(singletonBlock 37 block_37)
(singletonBlock 38 block_38))
(joinBlocks 39 1 1
(singletonBlock 39 block_39)
(singletonBlock 40 block_40))))
(joinBlocks 41 4 5
(joinBlocks 41 2 2
(joinBlocks 41 1 1
(singletonBlock 41 block_41)
(singletonBlock 42 block_42))
(joinBlocks 43 1 1
(singletonBlock 43 block_43)
(singletonBlock 44 block_44)))
(joinBlocks 45 2 3
(joinBlocks 45 1 1
(singletonBlock 45 block_45)
(singletonBlock 46 block_46))
(joinBlocks 47 1 2
(singletonBlock 47 block_47)
(joinBlocks 48 1 1
(singletonBlock 48 block_48)
(singletonBlock 49 block_49))))))
(joinBlocks 50 8 9
(joinBlocks 50 4 4
(joinBlocks 50 2 2
(joinBlocks 50 1 1
(singletonBlock 50 block_50)
(singletonBlock 51 block_51))
(joinBlocks 52 1 1
(singletonBlock 52 block_52)
(singletonBlock 53 block_53)))
(joinBlocks 54 2 2
(joinBlocks 54 1 1
(singletonBlock 54 block_54)
(singletonBlock 55 block_55))
(joinBlocks 56 1 1
(singletonBlock 56 block_56)
(singletonBlock 57 block_57))))
(joinBlocks 58 4 5
(joinBlocks 58 2 2
(joinBlocks 58 1 1
(singletonBlock 58 block_58)
(singletonBlock 59 block_59))
(joinBlocks 60 1 1
(singletonBlock 60 block_60)
(singletonBlock 61 block_61)))
(joinBlocks 62 2 3
(joinBlocks 62 1 1
(singletonBlock 62 block_62)
(singletonBlock 63 block_63))
(joinBlocks 64 1 2
(singletonBlock 64 block_64)
(joinBlocks 65 1 1
(singletonBlock 65 block_65)
(singletonBlock 66 block_66))))))))
end SquareFive
