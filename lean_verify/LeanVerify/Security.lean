import LeanVerify.Invariants
namespace LeanVerify
theorem fount_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : fountMint st amt val = none := by
  simp [fountMint, hLock]

theorem fount_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * fountUnitCostWei) : fountMint st amt val = none := by
  unfold fountMint
  simp [Nat.not_le_of_lt hUnder]

theorem fount_zero_owner_rejected (st : ContractState) :
    fountAcceptOwner st 0 = none := by
  simp [fountAcceptOwner]
end LeanVerify
