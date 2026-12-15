module

public import P.Core_M52620

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace SubmoduleExpr
variable {R : Type} [CommRing R] {A : Type} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem exists_word_eval_finset_inf {J : Type} (s : Finset J) (w : J → SubmoduleExpr R A ι) :
    ∃ w' : SubmoduleExpr R A ι, ∀ (M : int_102.{u} R) (U : A → M.Sub Unit), w'.eval U = s.inf fun j => (w j).eval U := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨(SubmoduleExpr.bot ι).comap 0, fun M U => by simp [eval]⟩
  | cons j s _ ih =>
    obtain ⟨v, e⟩ := ih
    exact ⟨(w j).inf v, fun M U => by simp only [eval, e, Finset.inf_cons]⟩

theorem exists_auxiliary_integer (w : SubmoduleExpr R A ι) (κ : Type) [Fintype κ] : ∃ w' : SubmoduleExpr R A (ι × κ),
    ∀ (M : int_102.{u} R) (U : A → M.Sub Unit), w'.eval U = int_102.Sub.wei_100 fun _ : κ => w.eval U := by
  obtain ⟨v, e⟩ := exists_word_eval_finset_inf.{u} Finset.univ fun j : κ => w.comap (complexity_select_option R fun i => (i, j))
  exact ⟨v, fun M U => by rw [e, int_102.Sub.coordinate_product_eq_inf]; rfl⟩

theorem submodule_eq_span_tensors (w : SubmoduleExpr R A ι) (w' : SubmoduleExpr R A κ) : ∃ v : SubmoduleExpr R A (ι × κ),
    ∀ (M : int_102.{u} R) (U : A → M.Sub Unit), v.eval U = (w.eval U).sum_bilinear_columns_mul_transpose (w'.eval U) := by
  obtain ⟨p, e⟩ := w.exists_auxiliary_integer.{u} κ
  obtain ⟨p', e'⟩ := w'.exists_auxiliary_integer.{u} ι
  classical
  exact ⟨p.inf (p'.comap fun (a : κ × ι) (b : ι × κ) => if a = b.swap then 1 else 0), fun M U => by
    rw [int_102.Sub.sum_bilinear_columns_mul_transpose, ← e, ← e']
    rfl⟩
end SubmoduleExpr

variable {N : Type} [SizedAtLeastTwo N] {K : Type} [Field K] {Q : configuration_space N → Prop}

theorem exists_configuration_slice_representation {M : Fin_101.{u} K} {F : configuration_space N → M.F} {A : Finset N} {ι : Type} [Fintype ι] {S : M.Sub ι}
    (hS : int_102.GeneratedSublattice (configuration_subspaces Q F A) ι S) : ∃ w : SubmoduleExpr K ({x // Q x} × ℝ) ι, w.eval (configuration_slice Q F) = S ∧
      ∀ (M' : Fin_101.{u} K) (F' : configuration_space N → M'.F) (𝒰 : Set (M'.Sub Unit)),
        (∀ x a, Q x → x.FiniteLeftContinuousFiltration A → (F' x).step a ∈ 𝒰) → int_102.GeneratedSublattice 𝒰 ι (w.eval (configuration_slice Q F')) := by
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, on, rfl⟩ := hU
    exact ⟨.gen (⟨x, hx⟩, a), rfl, fun _ _ _ h => .gen (h x a hx on)⟩
  | bot ι => exact ⟨.bot ι, rfl, fun _ _ _ _ => .bot ι⟩
  | inf _ _ h h' =>
    obtain ⟨⟨w, rfl, e⟩, w', rfl, e'⟩ := And.intro h h'
    exact ⟨w.inf w', rfl, fun _ _ _ h => (e _ _ _ h).inf (e' _ _ _ h)⟩
  | sup _ _ h h' =>
    obtain ⟨⟨w, rfl, e⟩, w', rfl, e'⟩ := And.intro h h'
    exact ⟨w.sup w', rfl, fun _ _ _ h => (e _ _ _ h).sup (e' _ _ _ h)⟩
  | map t _ h =>
    obtain ⟨w, rfl, e⟩ := h
    exact ⟨w.map t, rfl, fun _ _ _ h => (e _ _ _ h).map t⟩
  | comap t _ h =>
    obtain ⟨w, rfl, e⟩ := h
    exact ⟨w.comap t, rfl, fun _ _ _ h => (e _ _ _ h).comap t⟩

end Ari_102
