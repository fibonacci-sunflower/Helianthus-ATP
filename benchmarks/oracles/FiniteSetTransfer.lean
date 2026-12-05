import Init.Data.List.Sublist

namespace FiniteSetTransferOracle

theorem right_weakening : ∀ (elem : Type) (a b pad : List elem), a ⊆ b → a ⊆ pad ++ ([] ++ b) := by
  intro elem a b pad hab x hx
  exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr (hab hx))))

theorem append_swap : ∀ (elem : Type) (a b left right : List elem),
    a ⊆ left → b ⊆ right → a ++ b ⊆ right ++ left := by
  intro elem a b left right ha hb x hx
  cases List.mem_append.mp hx with
  | inl h => exact List.mem_append.mpr (.inr (ha h))
  | inr h => exact List.mem_append.mpr (.inl (hb h))

theorem reverse_membership : ∀ (elem : Type) (a tail : List elem),
    ∀ x : elem, x ∈ a.reverse ++ tail ↔ x ∈ tail ++ a := by
  intro elem a tail x
  simpa only [List.mem_append, List.mem_reverse] using (or_comm (a := x ∈ a) (b := x ∈ tail))

theorem cons_membership : ∀ (elem : Type) (x : elem) (a b target : List elem),
    x ∈ target → a ⊆ target → b ⊆ target → x :: (a ++ b) ⊆ target := by
  intro elem x a b target hx ha hb y mem
  cases List.mem_cons.mp mem with
  | inl equal => exact equal ▸ hx
  | inr inTail => exact (List.mem_append.mp inTail).elim (fun h => ha h) (fun h => hb h)

theorem false_drop_pad : ¬ (∀ (a b pad : List Nat), a ⊆ pad ++ b → a ⊆ b) := by
  intro h
  have bad := h [0] [] [0] (List.Subset.refl _) (by simp : (0 : Nat) ∈ [0])
  exact List.not_mem_nil bad

theorem clean : ∀ (a bridge target : List Nat), a ⊆ bridge → bridge ⊆ target → a ⊆ target := by
  intro a bridge target hab hbt x hx
  exact hbt (hab hx)

theorem disconnected (a bridge target hub remote n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 : List Nat) :
    n0 ⊆ hub → n1 ⊆ hub → n2 ⊆ hub → n3 ⊆ hub → n4 ⊆ hub → n5 ⊆ hub →
    n6 ⊆ hub → n7 ⊆ hub → n8 ⊆ hub → n9 ⊆ hub → n10 ⊆ hub → n11 ⊆ hub →
    hub ⊆ remote → a ⊆ bridge → bridge ⊆ target → a ⊆ target := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ hab hbt
  exact clean a bridge target hab hbt

theorem connected (a bridge target hub _remote n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 : List Nat) :
    n0 ⊆ hub → n1 ⊆ hub → n2 ⊆ hub → n3 ⊆ hub → n4 ⊆ hub → n5 ⊆ hub →
    n6 ⊆ hub → n7 ⊆ hub → n8 ⊆ hub → n9 ⊆ hub → n10 ⊆ hub → n11 ⊆ hub →
    hub ⊆ target → a ⊆ bridge → bridge ⊆ target → a ⊆ target := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ hab hbt
  exact clean a bridge target hab hbt

end FiniteSetTransferOracle
