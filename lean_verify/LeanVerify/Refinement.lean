import LeanVerify.Correctness
namespace LeanVerify
def fountInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (fountMint fountInit 2 (2 * fountUnitCostWei)).isSome = true := by decide
example : fountMint { fountInit with locked := 2 } 1 fountUnitCostWei = none := by decide
example : fountAcceptOwner fountInit 0 = none := by decide
end LeanVerify
