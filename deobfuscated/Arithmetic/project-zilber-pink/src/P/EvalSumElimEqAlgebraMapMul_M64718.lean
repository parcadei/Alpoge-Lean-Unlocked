module
public import P.BoundedLieFiltration_M72781

@[expose] public section

namespace Ari_102.PolynomialEliminationData.FiniteConfigurations_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {H G polar_bilinear_form NormalizedWeightCoordinates L Y P : Type} [Fintype H] [Fintype G] [Fintype polar_bilinear_form] [Fintype NormalizedWeightCoordinates] [Fintype L] [Fintype Y]
  [Fintype P] {κ : ℕ}

def exi_102 (fl : G → Equiv.Perm H) (v : H) (p : Bool × G) : H × G := (cond p.1 ((fl p.2)⁻¹ v) v, p.2)

structure DifferentialHeightFunctional (H G NormalizedWeightCoordinates L Y : Type) where
  converges_adically : ((BoundedLieFiltration ⊕ NormalizedWeightCoordinates) ⊕ H × L → F) → DifferentialHeightData
  lift_residue_array : H → ((BoundedLieFiltration ⊕ NormalizedWeightCoordinates) ⊕ L ⊕ (Bool × G) × Y → F) → DifferentialHeightData
  good : ∀ c y, c fail ≠ 1 → converges_adically (Sum.elim c y) = 1

variable (T : DifferentialHeightFunctional H G NormalizedWeightCoordinates L Y) (fl : G → Equiv.Perm H)

def DifferentialHeightFunctional.eval_sum_elim_eq_algebra_map_mul (c : BoundedLieFiltration ⊕ NormalizedWeightCoordinates → F) (x : H × L → F) (u : (H × G) × Y → F) : DifferentialHeightData :=
  T.converges_adically (Sum.elim c x) * ∏ v, T.lift_residue_array v (Sum.elim c (Sum.elim (fun l => x (v, l)) fun p => u (exi_102 fl v p.1, p.2)))
def DifferentialHeightFunctional.operator_family_lipschitz_bound (κ : ℕ) (s : finite_support_data) (X : polar_bilinear_form → H × L → F) : DifferentialHeightData :=
  ∑ c : polar_bilinear_form → BoundedLieFiltration ⊕ NormalizedWeightCoordinates → F, algebraic_independent_of_adjoin_eq_top (bounded_coefficient_condition κ s c) * ∏ b, ∑ u, T.eval_sum_elim_eq_algebra_map_mul fl (c b) (X b) u

def DifferentialHeightFunctional.admissible_ray_of_local_bounds (c : polar_bilinear_form → BoundedLieFiltration ⊕ NormalizedWeightCoordinates → F) (sl : Fin (2 * κ) → H × L → F) : DifferentialHeightData :=
  ∑ y : polar_bilinear_form × H × L → F, algebraic_independent_of_adjoin_eq_top ((∀ q : polar_bilinear_form × H × L, c q.1 fail ≠ 1 → y q = 0) ∧
    ∀ i : Fin (2 * κ), sl i = lie_word_functional_of_card_bound (fun b => c b fail = 1) (fun b p => y (b, p)) i) *
      ∏ b, T.converges_adically (Sum.elim (c b) fun p => y (b, p))

lemma DifferentialHeightFunctional.admissible_ray_of_bounded_coefficients {c : polar_bilinear_form → BoundedLieFiltration ⊕ NormalizedWeightCoordinates → F} (h : bounded_coefficient_condition κ none c) (X : polar_bilinear_form → H × L → F) :
    T.admissible_ray_of_local_bounds (κ := κ) c (fun i => lie_word_functional_of_card_bound (fun b => c b fail = 1) X i) = ∏ b, T.converges_adically (Sum.elim (c b) (X b)) := by
  classical
  let _ : Val := Val.aeval_zero_of_universal_vanishing
  have key : ∀ y : polar_bilinear_form × H × L → F, ((∀ q : polar_bilinear_form × H × L, c q.1 fail ≠ 1 → y q = 0) ∧
      ∀ i : Fin (2 * κ), lie_word_functional_of_card_bound (fun b => c b fail = 1) X i = lie_word_functional_of_card_bound (fun b => c b fail = 1) (fun b p => y (b, p)) i) ↔
      y = fun q => if c q.1 fail = 1 then X q.1 q.2 else 0 := by
    intro y
    constructor
    · rintro ⟨h0, hp⟩
      funext q
      obtain ⟨b, p⟩ := q
      by_cases hb : c b fail = 1
      · have hi := hp ⟨exi_111 (fun b => c b fail = 1) b, (submodule_indices_lt (S := fun b => c b fail = 1) hb).trans_le (by convert h.card_failure_support_le)⟩
        simp only [functional_apply_of_mem (S := fun b => c b fail = 1) hb] at hi
        simp [hb, hi]
      · simp [hb, h0 (b, p) hb]
    · rintro rfl
      refine ⟨fun q hq => by simp [hq], fun i => funext fun p => ?_⟩
      rw [lie_functional_apply_coordinate, lie_functional_apply_coordinate]
      exact congrFun (functional_congr_restrict fun j hj => by simp [hj]) _
  simp only [DifferentialHeightFunctional.admissible_ray_of_local_bounds, key, sum_indicator_eq_mul]
  refine Finset.prod_congr rfl fun b _ => ?_
  by_cases hb : c b fail = 1
  · simp [hb]
  · rw [T.good _ _ hb, T.good _ _ hb]

abbrev FiniteAdditiveEncoding (κ : ℕ) (H polar_bilinear_form NormalizedWeightCoordinates L P : Type) := polar_bilinear_form × (BoundedLieFiltration ⊕ NormalizedWeightCoordinates) ⊕ Fin (2 * κ) × H × L ↪ P

variable (e : FiniteAdditiveEncoding κ H polar_bilinear_form NormalizedWeightCoordinates L P)
def DifferentialHeightFunctional.coordinate_derivative_of_simple_root (Θ : P → F) : DifferentialHeightData :=
  algebraic_independent_of_adjoin_eq_top (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) * (algebraic_independent_of_adjoin_eq_top (bounded_coefficient_condition κ none fun b k => Θ (e (.inl (b, k)))) *
    T.admissible_ray_of_local_bounds (fun b k => Θ (e (.inl (b, k)))) fun i p => Θ (e (.inr (i, p))))
def DifferentialHeightFunctional.prime_ideal_extension_step (v : H) (Θ : P → F) (x : polar_bilinear_form → L → F) (w : polar_bilinear_form → (Bool × G) × Y → F) : DifferentialHeightData :=
  algebraic_independent_of_adjoin_eq_top (∀ i : Fin (2 * κ), (fun l => Θ (e (.inr (i, v, l)))) = lie_word_functional_of_card_bound (fun b => Θ (e (.inl (b, fail))) = 1) x i) *
    ∏ b, T.lift_residue_array v (Sum.elim (fun k => Θ (e (.inl (b, k)))) (Sum.elim (x b) (w b)))

lemma DifferentialHeightFunctional.ring (X : polar_bilinear_form → H × L → F) :
    ∑ u : polar_bilinear_form → (H × G) × Y → F, ∑ Θ : P → F, T.coordinate_derivative_of_simple_root e Θ *
      ∏ v, T.prime_ideal_extension_step e v Θ (fun b l => X b (v, l)) (fun b p => u b (exi_102 fl v p.1, p.2)) = T.operator_family_lipschitz_bound fl κ none X := by
  classical
  let _ : Val := Val.aeval_zero_of_universal_vanishing
  let Ψ : (polar_bilinear_form → BoundedLieFiltration ⊕ NormalizedWeightCoordinates → F) → (Fin (2 * κ) → H × L → F) → DifferentialHeightData := fun c sl =>
    algebraic_independent_of_adjoin_eq_top (sl = fun i : Fin (2 * κ) => lie_word_functional_of_card_bound (fun b => c b fail = 1) X i) * (algebraic_independent_of_adjoin_eq_top (bounded_coefficient_condition κ none c) * (T.admissible_ray_of_local_bounds c sl *
      ∏ b, ∑ w : (H × G) × Y → F, ∏ v,
        T.lift_residue_array v (Sum.elim (c b) (Sum.elim (fun l => X b (v, l)) fun p => w (exi_102 fl v p.1, p.2)))))
  have hS : ∀ (S : polar_bilinear_form → Prop) (sl : Fin (2 * κ) → H × L → F),
      (∀ v : H, ∀ i : Fin (2 * κ), (fun l => sl i (v, l)) = lie_word_functional_of_card_bound S (fun b l => X b (v, l)) i) ↔
        sl = fun i : Fin (2 * κ) => lie_word_functional_of_card_bound S X i := by
    intro S sl
    simp only [funext_iff, lie_functional_apply_coordinate, Prod.forall]
    exact ⟨fun h i v l => h v i l, fun h v i l => h i v l⟩
  have hU : ∀ c : polar_bilinear_form → BoundedLieFiltration ⊕ NormalizedWeightCoordinates → F, (∑ u : polar_bilinear_form → (H × G) × Y → F, ∏ v, ∏ b,
      T.lift_residue_array v (Sum.elim (c b) (Sum.elim (fun l => X b (v, l)) fun p => u b (exi_102 fl v p.1, p.2)))) =
      ∏ b, ∑ w : (H × G) × Y → F, ∏ v,
        T.lift_residue_array v (Sum.elim (c b) (Sum.elim (fun l => X b (v, l)) fun p => w (exi_102 fl v p.1, p.2))) := fun c =>
    (Finset.sum_congr rfl fun u _ => Finset.prod_comm).trans
      (sum_pi_prod_eq_prod_sum (X := fun _ : polar_bilinear_form => (H × G) × Y → F) fun b w => ∏ v,
        T.lift_residue_array v (Sum.elim (c b) (Sum.elim (fun l => X b (v, l)) fun p => w (exi_102 fl v p.1, p.2))))
  have hA : ∀ Θ : P → F, ∑ u : polar_bilinear_form → (H × G) × Y → F, T.coordinate_derivative_of_simple_root e Θ *
      ∏ v, T.prime_ideal_extension_step e v Θ (fun b l => X b (v, l)) (fun b p => u b (exi_102 fl v p.1, p.2)) =
      algebraic_independent_of_adjoin_eq_top (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) *
        Ψ (fun b k => Θ (e (.inl (b, k)))) fun i p => Θ (e (.inr (i, p))) := by
    intro Θ
    rw [← Finset.mul_sum]
    simp only [DifferentialHeightFunctional.prime_ideal_extension_step, Finset.prod_mul_distrib, prod_indicator_eq_indicator_forall]
    rw [← Finset.mul_sum, hU (fun b k => Θ (e (.inl (b, k)))),
      indicator_congr (hS (fun b => Θ (e (.inl (b, fail))) = 1) fun i p => Θ (e (.inr (i, p))))]
    simp only [Ψ, DifferentialHeightFunctional.coordinate_derivative_of_simple_root]
    ring
  have hD : ∀ c : polar_bilinear_form → BoundedLieFiltration ⊕ NormalizedWeightCoordinates → F, ∑ sl, Ψ c sl = algebraic_independent_of_adjoin_eq_top (bounded_coefficient_condition κ none c) * ∏ b, ∑ u, T.eval_sum_elim_eq_algebra_map_mul fl (c b) (X b) u := by
    intro c
    simp only [Ψ, sum_indicator_eq_mul]
    by_cases h : bounded_coefficient_condition κ none c
    · rw [T.admissible_ray_of_bounded_coefficients h X]
      congr 1
      simp only [DifferentialHeightFunctional.eval_sum_elim_eq_algebra_map_mul, ← Finset.mul_sum, Finset.prod_mul_distrib]
    · rw [indicator_eq_zero_of_not h, zero_mul, zero_mul]
  rw [Finset.sum_comm]
  calc _ = ∑ Θ : P → F, algebraic_independent_of_adjoin_eq_top (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) *
        Ψ (fun b k => Θ (e (.inl (b, k)))) (fun i p => Θ (e (.inr (i, p)))) :=
        Finset.sum_congr rfl fun Θ _ => hA Θ
    _ = ∑ a : polar_bilinear_form × (BoundedLieFiltration ⊕ NormalizedWeightCoordinates) ⊕ Fin (2 * κ) × H × L → F,
        Ψ (fun b k => a (.inl (b, k))) (fun i p => a (.inr (i, p))) :=
        sum_extend_relation_terms (0 : F) e e.injective fun a => Ψ (fun b k => a (.inl (b, k))) fun i p => a (.inr (i, p))
    _ = ∑ c' : polar_bilinear_form × (BoundedLieFiltration ⊕ NormalizedWeightCoordinates) → F, ∑ sl' : Fin (2 * κ) × H × L → F,
        Ψ (fun b k => c' (b, k)) (fun i p => sl' (i, p)) := sum_pi_sum_type_mul _
    _ = ∑ c' : polar_bilinear_form × (BoundedLieFiltration ⊕ NormalizedWeightCoordinates) → F, ∑ sl, Ψ (fun b k => c' (b, k)) sl :=
        Finset.sum_congr rfl fun c' _ => sum_curry_eq_sum fun sl => Ψ (fun b k => c' (b, k)) sl
    _ = ∑ c, ∑ sl, Ψ c sl := sum_curry_eq_sum fun c => ∑ sl, Ψ c sl
    _ = T.operator_family_lipschitz_bound fl κ none X := Finset.sum_congr rfl fun c _ => hD c

def LocalSiegelChart (fl : G → Equiv.Perm H) : Prop := ∀ Q : H → Prop, (∀ v i, Q (fl i v) ↔ Q v) → ∀ v v', Q v → Q v'

lemma siegel_chart_product_identity {Z : Type} [Fintype Z] [Nonempty H] {fl : G → Equiv.Perm H} (h : LocalSiegelChart fl) (i₀ : G) (f : H → Z → DifferentialHeightData) :
    ∑ θ : H × G → Z, ∏ v, (algebraic_independent_of_adjoin_eq_top (∀ p, θ (exi_102 fl v p) = θ (exi_102 fl v (false, i₀))) * f v (θ (exi_102 fl v (false, i₀)))) =
      ∑ y, ∏ v, f v y := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty H›
  symm
  refine Fintype.sum_of_injective (fun y _ => y) (fun a b h => congrFun h (v₀, i₀)) _ _ ?_ ?_
  · intro θ hθ
    by_contra eva_108
    apply hθ
    have wed_100 : ∀ v p, θ (exi_102 fl v p) = θ (exi_102 fl v (false, i₀)) := fun v =>
      of_indicator_ne_zero (left_ne_zero_of_mul (Finset.prod_ne_zero_iff.1 eva_108 v (Finset.mem_univ _)))
    have he : ∀ v i, θ (v, i) = θ (v, i₀) := fun v i => wed_100 v (false, i)
    have hq : ∀ v, θ (v, i₀) = θ (v₀, i₀) := by
      refine fun v => h (fun w => θ (w, i₀) = θ (v₀, i₀)) (fun v i => ?_) v₀ v rfl
      have h1 := wed_100 (fl i v) (true, i)
      simp only [exi_102, Bool.cond_true, Bool.cond_false, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h1
      rw [← h1, he v i]
    refine ⟨θ (v₀, i₀), funext fun q => ?_⟩
    obtain ⟨v, i⟩ := q
    rw [he v i, hq v]
  · intro y
    simp [indicator_eq_one_of_true]

end
end Ari_102.PolynomialEliminationData.FiniteConfigurations_1
