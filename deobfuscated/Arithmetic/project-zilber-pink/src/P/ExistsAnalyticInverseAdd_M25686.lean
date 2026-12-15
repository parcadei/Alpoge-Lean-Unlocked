module

public import P.ArithmeticFunctionFamilyOfIntertwining_M61352

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition
open Ari_102.PrimeLocalAnalysis
variable {K : Type} [Field K] {M : Fin_101.{0} K}

section Over
variable {Z Z' : Type} {L : Z → Sig_100 M} {L' : Z' → Sig_100 M} {φ φ' : Moc_101 M}

def Over (L : Z → Sig_100 M) (φ : Moc_101 M) : Prop := ∀ ψ, (∀ z, (L z).com_120 ψ) → Commute ψ φ

theorem Over.fif_100 (z : Z) (f : ℝ → K) : Over L ((L z).fif_100 f) := fun _ hψ => (hψ z f).symm
theorem Over.mul (h : Over L φ) (h' : Over L φ') : Over L (φ * φ') := fun ψ hψ =>
  (h ψ hψ).mul_right (h' ψ hψ)
theorem Over.exi_104 {u : (Moc_101 M)ˣ} (h : Over L u.1) : Over L u⁻¹.1 := fun ψ hψ =>
  (h ψ hψ).units_inv_right
theorem Over.smooth_second_derivative (keep : ∀ z z', (L z).weighted_witt_matrix_condition (L' z').up ∧ (L z).weighted_witt_matrix_condition (L' z').exi_145)
    (h : Over L φ) (h' : Over L' φ') : Commute φ φ' :=
  h' φ fun z' f => h _ fun z => Sig_100.compatible_weighted_locus (keep z z').1 (keep z z').2 f
end Over

section AdmissibleSubobjectAction
variable {p n D : ℕ} [Fact p.Prime] {L : ZMod (p ^ n) → Sig_100 M} {c c' : ℝ}

theorem _root_.Ari_102.Pri_101.WittUnitExpansion.over (u : WittUnitExpansion L D c) (ξ : WittVector p K) :
    Over L (u.U ξ).1 := fun ψ hψ => (u.adjoint_commutator_estimate ψ hψ).1 ξ
theorem _root_.Ari_102.Pri_101.WittUnitExpansion.stabilizer_of_filtration_compatible (u : WittUnitExpansion L D c) (ξ : WittVector p K) {T : M.Sub Unit}
    (h : ∀ z, (L z).filtration_pair_compatible_1 T) : Stab (u.U ξ).1 T := ((u.trace_span_of_paired_scalars T h).1 ξ).1
theorem _root_.Ari_102.Pri_101.WittUnitExpansion.inverse_stabilizes_filtration (u : WittUnitExpansion L D c) (ξ : WittVector p K) {T : M.Sub Unit}
    (h : ∀ z, (L z).filtration_pair_compatible_1 T) : Stab (u.U ξ)⁻¹.1 T := ((u.trace_span_of_paired_scalars T h).1 ξ).2
def _root_.Ari_102.Pri_101.WittUnitExpansion.mono (u : WittUnitExpansion L D c) (h : c ≤ c') : WittUnitExpansion L D c' :=
  { u with
    automorphy_factor_action := fun ξ ε => (u.automorphy_factor_action ξ ε).mono (by gcongr)
    pt := fun z => (u.pt z).mono (by gcongr) }
end AdmissibleSubobjectAction

theorem commute_of_stabilizes_complements {φ e : Moc_101 M} (he : e * e = e) (h : Stab φ (res_100 e))
    (h' : Stab φ (res_100 (1 - e))) :
    Commute φ e := by
  have lie_bracket_eq_zero_of_ne : (1 - e) * (1 - e) = 1 - e := by noncomm_ring; rw [he]; abel
  have h1 := (support_le_iff_idempotent_mul_eq he).1 ((im_real_matrix_mul φ e).trans_le h)
  have h2 := (support_le_iff_idempotent_mul_eq lie_bracket_eq_zero_of_ne).1 ((im_real_matrix_mul φ _).trans_le h')
  have key : e * φ - e * (φ * e) = 0 := by
    rw [← neg_eq_zero, ← sub_eq_zero.2 h2]; noncomm_ring
  exact ((sub_eq_zero.1 key).trans h1).symm
section Prod
variable {σ : Type}

theorem list_prod_map_mul {A : Type} [Monoid A] {f g : σ → A}
    (h : ∀ β β', β ≠ β' → Commute (g β) (f β'))
    {l : List σ} (hl : l.Nodup) :
    (l.map fun β => f β * g β).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
    have hc : Commute (g b) (l.map f).prod :=
      Commute.list_prod_right _ _ (List.forall_mem_map.2 fun β hβ => h b β fun e => hb (e ▸ hβ))
    simp only [List.map_cons, List.prod_cons, ih hl, mul_assoc, hc.left_comm]
theorem stabilizes_list_prod {f : σ → Moc_101 M} {S : M.Sub Unit} (h : ∀ β, Stab (f β) S) (l : List σ) :
    Stab (l.map f).prod S := by
  induction l with
  | nil => exact Stab.tendsto_of_flat_valuation_transfer S
  | cons b l ih => simpa only [List.map_cons, List.prod_cons] using (h b).mul ih
theorem matrix_norm_scaling_list_prod_1 {f : σ → Moc_101 M} {x : M.F} {c : ℝ} (h : ∀ β, MatrixNormScaling (f β) x x c)
    (l : List σ) :
    MatrixNormScaling (l.map f).prod x x (l.length * c) := by
  induction l with
  | nil => simpa using MatrixNormScaling.matrix_norm_scaling_refl fun a => Stab.tendsto_of_flat_valuation_transfer (x.step a)
  | cons b l ih =>
    simpa [add_mul, add_comm] using (h b).mul ih
variable [Fintype σ]

def ordered_product {A : Type} [Monoid A] (f : σ → A) : A := (Finset.univ.toList.map f).prod

theorem ordered_product_one {A : Type} [Monoid A] : ordered_product (fun _ : σ => (1 : A)) = 1 := by
  simp [ordered_product]
variable {Z : σ → Type} {L : ∀ β, Z β → Sig_100 M}
  (keep : ∀ β β', β ≠ β' → ∀ z z', (L β z).weighted_witt_matrix_condition (L β' z').up ∧ (L β z).weighted_witt_matrix_condition (L β' z').exi_145)
include keep

theorem ordered_product_mul {f g : σ → Moc_101 M} (hf : ∀ β, Over (L β) (f β)) (hg : ∀ β, Over (L β) (g β)) :
    ordered_product f * ordered_product g = ordered_product fun β => f β * g β :=
  (list_prod_map_mul (fun β β' eva_108 => Over.smooth_second_derivative (keep β β' eva_108) (hg β) (hf β'))
    (Finset.nodup_toList _)).symm
def unit_over_family (u : σ → (Moc_101 M)ˣ) (hu : ∀ β, Over (L β) (u β).1) : (Moc_101 M)ˣ where
  val := ordered_product fun β => (u β).1
  inv := ordered_product fun β => (u β)⁻¹.1
  val_inv := by simp only [ordered_product_mul keep hu fun β => (hu β).exi_104, Units.mul_inv, ordered_product_one]
  inv_val := by simp only [ordered_product_mul keep (fun β => (hu β).exi_104) hu, Units.inv_mul, ordered_product_one]
end Prod

end Ari_102.Pri_101.prime_power_bound_condition
