module
public import P.ResidueCongrMul_M76217
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation
open AbcStatement_1 NumberField MvPolynomial Module Matrix w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.EffectiveHeightBounds

theorem ht_nonneg_of_number_field {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P) (hg : g ≤ g') :
    Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem exceptional_mono_1 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : Exceptional_1 e t) (he : e ≤ e') :
    Exceptional_1 e' t := by
  obtain ⟨H, h0, hb, hz⟩ := h
  exact ⟨H, h0, effective_form_bound_mono hb he, hz⟩

theorem alg_111 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : Alg_102 g y x)
    (hg : g ≤ g') : Alg_102 g' y x :=
  exceptional_mono_1 h hg

theorem arithmetic_tuple_bound_mono {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r r' : ℝ} {t : σ → F}
    (h : bounded_field_coordinates e r t) (he : e ≤ e') (hr : r ≤ r') : bounded_field_coordinates e' r' t := by
  obtain ⟨H, h0, hd, hc, hz⟩ := h
  exact ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩

theorem finset_bound_mono {τ K : Type} [Field K] {g g' : ℕ} {y : τ → K} {S : Finset K} (h : subgroup_growth_condition g y S) (hg : g ≤ g') :
    subgroup_growth_condition g' y S :=
  ⟨h.1.trans hg, fun x hx => alg_111 (h.2 x hx) hg⟩

theorem point_complexity_antitone {τ K F : Type} [Field K] [Field F] {e e' : ℕ} {y : τ → K} {z : FieldValuedPoint K F}
    (h : point_complexity_bound e y z) (he : e' ≤ e) : point_complexity_bound e' y z :=
  fun f hf => h f (alg_111 hf he)

namespace AnalyticLocalSection
variable (X : AnalyticLocalSection)

theorem polynomial_size_bounds_mono_2 {g g' : ℕ} (h : X.Pol_100 g) (hg : g ≤ g') : X.Pol_100 g' :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg,
    ⟨fun j => alg_111 (h.size.1 j) hg, fun l => alg_111 (h.size.2.1 l) hg,
      fun i => alg_111 (h.size.2.2 i) hg⟩⟩

theorem negligible_height_bound_nonneg {N : ℕ} {J : ℝ} (h : X.has_negligible_height N J) : 0 ≤ J :=
  (Nat.cast_nonneg N).trans h.1

theorem genus_height_bound_mono {g g' : ℕ} {J : ℝ} (h : X.genus_height_bound_2 g J) (hg : g ≤ g') (blo_104 : 0 ≤ J) : X.genus_height_bound_2 g' J := by
  have hm : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hg) blo_104
  exact ⟨fun l => (h.1 l).trans hm, fun i => (h.2 i).trans hm⟩

theorem negligible_height_mono {N N' : ℕ} {J : ℝ} (h : X.has_negligible_height N J) (hN : N' ≤ N) : X.has_negligible_height N' J := by
  refine ⟨(Nat.cast_le.mpr hN).trans h.1, fun k => le_trans ?_ (h.2 k)⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (ht_nonneg_of_number_field _)

theorem arithmetic_scale_of_bound_le {g g' e e' : ℕ} {J : ℝ} (h : X.ArithmeticScaleConditions g e J) (hg : g ≤ g') (he : e' ≤ e) :
    X.ArithmeticScaleConditions g' e' J :=
  ⟨polynomial_size_bounds_mono_2 X h.1 hg, genus_height_bound_mono X h.2.1 hg (negligible_height_bound_nonneg X h.2.2.1), negligible_height_mono X h.2.2.1 he,
    point_complexity_antitone h.2.2.2 he⟩

theorem prime_power_fiber_scaling_mono {g g' : ℕ} {Φ : Finset X.K} (h : X.PrimePowerFiberScaling g Φ) (hg : g ≤ g') : X.PrimePowerFiberScaling g' Φ :=
  ⟨finset_bound_mono h.1 hg, h.2⟩

theorem separated_basis_data_mono {g g' : ℕ} {κ : Type} {v : κ → Derivation ℚ X.K X.K} (h : X.SeparatedBasisData g v) (hg : g ≤ g') :
    X.SeparatedBasisData g' v :=
  ⟨h.1, h.2.1, fun a i => alg_111 (h.2.2 a i) hg⟩

theorem derivation_family_condition_mono {g g' r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} (h : X.rational_derivation_family_condition g v)
    (hg : g ≤ g') : X.rational_derivation_family_condition g' v :=
  ⟨separated_basis_data_mono X h.1 hg, h.2⟩

theorem degree_radius_condition_mono {e e' : ℕ} {r r' : ℝ} (h : X.degree_radius_condition e r) (he : e ≤ e') (hr : r ≤ r') : X.degree_radius_condition e' r' :=
  h.imp (fun h => exceptional_mono_1 h he) fun h => arithmetic_tuple_bound_mono h he hr

theorem discriminant_error_absorption {Λ Λ' : ℝ} (h : Λ ≤ Λ') (w : Option Nat.Primes) : bound Λ w ≤ bound Λ' w := by
  cases w with
  | none => exact Real.exp_le_exp.mpr h
  | some q => exact le_rfl

theorem derivation_bound_condition_mono {E : Finset Nat.Primes} {Φ : Finset X.K} {r : ℕ} {v : Fin r → Derivation ℚ X.K X.K}
    {Λ Λ' : ℝ} (h : X.derivation_bound_condition E Φ v Λ) (hΛ : Λ ≤ Λ') : X.derivation_bound_condition E Φ v Λ' := by
  obtain ⟨e, he, hb⟩ := h
  exact ⟨e, he, fun w f hf ha a => (hb w f hf ha a).trans (discriminant_error_absorption hΛ w)⟩

theorem iterated_growth_comparison (mono : wronskian_product_bounds_transfer) {G G' : ℕ → ℕ} (values : ded_100 G) (hG : Num_100 G) {g g₁ k : ℕ}
    {J : ℝ} (hg₁ : g ≤ g₁) (hk : g₁ ≤ G^[k] g) (hG' : ∀ b ≥ g, G^[k + 1 + 3] b ≤ G' b) (h : X.Wro_100 G' g J) :
    X.ArithmeticScaleConditions g₁ (G g₁) J := by
  have hle : g₁ ≤ G g₁ := (Num_100.weight_lt_of_boundary_bound hG g₁).le
  have hk' : G g₁ ≤ G^[k + 1] g := by
    rw [Function.iterate_succ_apply']; exact hG.1 hk
  have hd := mono G G' X g (G g₁) (k + 1) J hG (hg₁.trans hle) hk' hG' h
  have hr := (values X (G g₁) J).1 hd
  exact ⟨polynomial_size_bounds_mono_2 X h.1 hg₁, genus_height_bound_mono X h.2.1 hg₁ (negligible_height_bound_nonneg X hr.2.2.1), hr.2.2.1, hr.2.2.2⟩

def reconstruction_field (hy : AlgebraicIndependent ℚ X.y) : FinitelyIndexedField := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hy⟩

def indexed_field_of_size_bounds {g : ℕ} (h : X.Pol_100 g) : FinitelyIndexedField := reconstruction_field X h.indep

end AnalyticLocalSection
end w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation
