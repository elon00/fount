import LeanVerify.Transitions
namespace LeanVerify
def fountSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= fountMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
