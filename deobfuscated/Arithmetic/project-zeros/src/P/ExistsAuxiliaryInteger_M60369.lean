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
  | empty => exact ⟨.comap 0 (.bot ι), fun M U => by simp [SubmoduleExpr.eval]⟩
  | cons j s hj ih =>
    obtain ⟨v, wed_100⟩ := ih
    exact ⟨.inf (w j) v, fun M U => by simp [SubmoduleExpr.eval, wed_100]⟩

theorem exists_auxiliary_integer (w : SubmoduleExpr R A ι) (κ : Type) [Fintype κ] : ∃ w' : SubmoduleExpr R A (ι × κ),
    ∀ (M : int_102.{u} R) (U : A → M.Sub Unit), w'.eval U = int_102.Sub.wei_100 fun _ : κ => w.eval U := by
  obtain ⟨v, wed_100⟩ :=
    exists_word_eval_finset_inf Finset.univ fun j : κ => SubmoduleExpr.comap (complexity_select_option R fun i : ι => (i, j)) w
  exact ⟨v, fun M U => by rw [wed_100, int_102.Sub.coordinate_product_eq_inf]; rfl⟩

theorem submodule_eq_span_tensors (w : SubmoduleExpr R A ι) (w' : SubmoduleExpr R A κ) : ∃ v : SubmoduleExpr R A (ι × κ),
    ∀ (M : int_102.{u} R) (U : A → M.Sub Unit), v.eval U = (w.eval U).sum_bilinear_columns_mul_transpose (w'.eval U) := by
  obtain ⟨v₁, h₁⟩ := exists_auxiliary_integer.{u} w κ
  obtain ⟨v₂, h₂⟩ := exists_auxiliary_integer.{u} w' ι
  classical
  exact ⟨.inf v₁ (.comap (fun (p : κ × ι) (q : ι × κ) => if p = q.swap then 1 else 0) v₂),
    fun M U => by
      simp only [SubmoduleExpr.eval, int_102.Sub.sum_bilinear_columns_mul_transpose]
      rw [h₁, h₂]⟩
end SubmoduleExpr

variable {N : Type} [SizedAtLeastTwo N] {K : Type} [Field K] {Q : configuration_space N → Prop}

theorem exists_configuration_slice_representation {M : Fin_101.{u} K} {F : configuration_space N → M.F} {A : Finset N} {ι : Type} [Fintype ι] {S : M.Sub ι}
    (hS : int_102.GeneratedSublattice (configuration_subspaces Q F A) ι S) : ∃ w : SubmoduleExpr K ({x // Q x} × ℝ) ι, w.eval (configuration_slice Q F) = S ∧
      ∀ (M' : Fin_101.{u} K) (F' : configuration_space N → M'.F) (𝒰 : Set (M'.Sub Unit)),
        (∀ x a, Q x → x.FiniteLeftContinuousFiltration A → (F' x).step a ∈ 𝒰) → int_102.GeneratedSublattice 𝒰 ι (w.eval (configuration_slice Q F')) := by
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, hA, rfl⟩ := hU
    exact ⟨.gen (⟨x, hx⟩, a), rfl, fun _ _ _ h => .gen (h x a hx hA)⟩
  | bot ι => exact ⟨.bot ι, rfl, fun _ _ _ _ => .bot ι⟩
  | inf _ _ ih ih' =>
    obtain ⟨w, rfl, hw⟩ := ih
    obtain ⟨w', rfl, hw'⟩ := ih'
    exact ⟨.inf w w', rfl, fun M' F' 𝒰 h => (hw M' F' 𝒰 h).inf (hw' M' F' 𝒰 h)⟩
  | sup _ _ ih ih' =>
    obtain ⟨w, rfl, hw⟩ := ih
    obtain ⟨w', rfl, hw'⟩ := ih'
    exact ⟨.sup w w', rfl, fun M' F' 𝒰 h => (hw M' F' 𝒰 h).sup (hw' M' F' 𝒰 h)⟩
  | map t _ ih =>
    obtain ⟨w, rfl, hw⟩ := ih
    exact ⟨.map t w, rfl, fun M' F' 𝒰 h => (hw M' F' 𝒰 h).map t⟩
  | comap t _ ih =>
    obtain ⟨w, rfl, hw⟩ := ih
    exact ⟨.comap t w, rfl, fun M' F' 𝒰 h => (hw M' F' 𝒰 h).comap t⟩

end Ari_102
