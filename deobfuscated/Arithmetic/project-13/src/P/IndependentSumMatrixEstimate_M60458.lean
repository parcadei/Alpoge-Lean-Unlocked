import P.ModularPrimeCongruenceCondition_M23115
import P.PrimeCongruenceCondition_M56422
import P.SubmodulePreorder_M60356

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1

namespace modular_prime_congruence_condition

variable {p : ℕ} [Fact p.Prime]

theorem lifted_basis_row_transform {A σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (s : witt_vector_ring p) {M : Matrix σ A (witt_vector_ring p)}
    (hM : IntegralDifferentialBasis M) :
    IntegralDifferentialBasis (paired_row_transform top bot s M) := by
  have hsep : ∀ β β', bot β' ≠ top β := fun β β' h => Sum.inl_ne_inr (hinj h.symm)
  unfold IntegralDifferentialBasis at hM ⊢
  rw [Fintype.linearIndependent_iff] at hM ⊢
  intro g hg
  set s₀ := s.coeff 0
  set g' : σ → PrimeLocalAnalysis.padic_matrix_set_transform p := fun γ => g γ + ∑ β, if bot β =
      γ then g (top β) * s₀ else 0 with hg'
  have key : ∑ γ, g' γ • (fun l => (M γ l).coeff 0) = 0 := by
    rw [← hg]
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, paired_row_transform, hg']
    simp only [← WittVector.constantCoeff_apply, map_add, map_sum,
        apply_ite WittVector.constantCoeff, map_mul,
      map_zero]
    simp only [WittVector.constantCoeff_apply, add_mul, mul_add, Finset.sum_add_distrib,
        Finset.sum_mul, Finset.mul_sum,
      mul_ite, ite_mul, mul_zero, zero_mul]
    congr 1
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [s₀]
    ring
  have h0 := hM g' key
  have htop : ∀ β, g (top β) = 0 := fun β => by
    have := h0 (top β)
    simpa [hg', hsep β] using this
  intro γ
  have := h0 γ
  simpa [hg', htop] using this

def witt_row_transform_1 {A σ B : Type} [DecidableEq σ] (top bot : B → σ) (t : witt_vector_ring p)
    (w : Matrix σ A (witt_vector_ring p))
    (S : Finset B) : Matrix σ A (witt_vector_ring p) :=
  fun α l => w α l + ∑ β ∈ S, if top β = α then t * w (bot β) l else 0

theorem witt_row_transform_eq_paired {A σ B : Type} [DecidableEq σ] (top bot : B → σ) (t : witt_vector_ring p)
    (w : Matrix σ A (witt_vector_ring p))
    (S : Finset B) : witt_row_transform_1 top bot t w S =
        paired_row_transform (fun β : S => top β) (fun β : S => bot β) t w := by
  ext α l
  simp only [witt_row_transform_1, paired_row_transform]
  rw [Finset.sum_coe_sort S (fun β => if top β = α then t * w (bot β) l else 0)]

theorem lifted_basis_witt_row_transform {A σ B : Type} [Fintype σ] [DecidableEq σ] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (t : witt_vector_ring p) {w : Matrix σ A (witt_vector_ring p)}
    (hw : IntegralDifferentialBasis w)
    (S : Finset B) : IntegralDifferentialBasis (witt_row_transform_1 top bot t w S) := by
  rw [witt_row_transform_eq_paired]
  refine lifted_basis_row_transform ?_ t hw
  have h : (Sum.elim (fun β : S => top β) fun β : S => bot β) =
      Sum.elim top bot ∘ Sum.map Subtype.val Subtype.val := by
    funext x
    rcases x with x | x <;> rfl
  rw [h]
  exact hinj.comp (Function.Injective.sumMap Subtype.val_injective Subtype.val_injective)

theorem witt_row_transform_insert {A σ B : Type} [DecidableEq σ] [DecidableEq B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (t : witt_vector_ring p) (w : Matrix σ A (witt_vector_ring p))
    {S : Finset B} {β : B}
    (hβ : β ∉ S) : witt_row_transform_1 top bot t w (insert β S) =
      (witt_row_transform_1 top bot t w S).updateRow (top β)
        (witt_row_transform_1 top bot t w S (top β) + ((p : witt_vector_ring p) ^ 0 * t) • witt_row_transform_1 top bot t w S
            (bot β)) := by
  have hsep : ∀ β', top β' ≠ bot β := fun β' h => Sum.inl_ne_inr (hinj h)
  funext α l
  simp only [witt_row_transform_1, Matrix.updateRow_apply, Finset.sum_insert hβ, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul,
    pow_zero, one_mul]
  by_cases hα : α = top β
  · subst hα
    simp only [↓reduceIte, hsep, Finset.sum_const_zero, add_zero]
    ring
  · simp only [hα, (Ne.symm hα : top β ≠ α), ↓reduceIte, zero_add]

theorem witt_matrix_local_measure_bound [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ξ : local_measure_index W n}
    {κ : ℝ} {ζ : IndependentSum W n} (hR : SumPullbackCompatibility ζ ξ κ) {A σ B : Type} [Fintype A] [DecidableEq A]
        [Fintype σ]
    [DecidableEq σ] [Fintype B] (Z : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p))
        (top bot : B → σ) (t : witt_vector_ring p)
    (b : σ × Fin n → ℝ≥0) (int_109 : siegel_uniformization_1 (fun ω α => Z α ω)) (hw : IntegralDifferentialBasis w)
    (hinj : Function.Injective (Sum.elim top bot)) (hb : ∀ β j, b (top β, j) = b (bot β, j)) :
    ξ Z (paired_row_transform top bot t w) b = ξ Z w b := by
  classical
  have key : ∀ S : Finset B, ξ Z (witt_row_transform_1 top bot t w S) b = ξ Z w b := by
    intro S
    induction S using Finset.induction_on with
    | empty => congr 1; ext α l; simp [witt_row_transform_1]
    | insert β S hβ ih =>
      have eva_108 : top β ≠ bot β := fun h => Sum.inl_ne_inr (hinj h)
      rw [witt_row_transform_insert hinj t w hβ, hR.finite_polynomial_system_estimate Z _ b (top β) (bot β) 0 t eva_108 int_109
          (lifted_basis_witt_row_transform hinj t hw S)
        (fun m => by simp only [add_zero, hb]; exact le_rfl), ih]
  have hu : paired_row_transform top bot t w = witt_row_transform_1 top bot t w Finset.univ := by
    ext α l
    simp only [paired_row_transform, witt_row_transform_1]
  rw [hu]
  exact key _

end modular_prime_congruence_condition

theorem modular_prime_criterion : modular_prime_congruence_condition := by
  intro p _ _ W n ξ κ ζ hR A σ B _ _ _ _ _ Z w top bot k N s a b int_109 hw hinj hb
  have h_loc_20222 : ∀ t, ξ Z (paired_row_transform top bot t w) b = ξ Z w b := fun t =>
    modular_prime_congruence_condition.witt_matrix_local_measure_bound hR Z w top bot t b int_109 hw hinj hb
  have hm : weighted_edge_functional κ top bot b = 0 := by
    unfold weighted_edge_functional
    refine Finset.sum_eq_zero fun β _ => ?_
    simp only [hb, sub_self]
  refine ⟨PrimeLocalAnalysis.weighted_order_bound.frobenius_transcendence_condition _, ?_, ?_, ?_⟩
  · rw [weighted_atlas_transform.TranscendentalParameter.recover_lattice_coordinate, h_loc_20222]
  · exact Eventually.of_forall fun t => by rw [weighted_atlas_transform.TranscendentalParameter.recover_lattice_coordinate, h_loc_20222]
  · simp only [h_loc_20222, hm, weighted_atlas_transform.TranscendentalParameter.single_depth_eq_pairing, weighted_atlas_transform.TranscendentalParameter.coefficient_bound_of_algebraic_independence, weighted_atlas_transform.TranscendentalParameter.specialization_relation_vanishes, ENNReal.toReal_zero, sub_zero,
        le_refl]

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1

namespace prime_congruence_condition_1

variable {p : ℕ} [Fact p.Prime] [NeZero p]

theorem weighted_edge_functional_add {n : ℕ} (κ : ℝ) {σ B : Type} [Fintype B] (top bot : B → σ)
    (a b : σ × Fin n → ℝ≥0) :
    weighted_edge_functional κ top bot (a + b) = weighted_edge_functional κ top bot a + weighted_edge_functional κ top bot b := by
  unfold weighted_edge_functional
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [number_field_zeta_condition.paired_integrals_eq_diagonal, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]
  ring

theorem bilinear_transform_identity {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ξ : local_measure_index W n} {κ : ℝ} {ζ : IndependentSum W n}
    (hR : SumPullbackCompatibility ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    {Z : A → characteristic_locus → ZMod (p ^ n)} {w : Matrix σ A (witt_vector_ring p)} (int_109 : siegel_uniformization_1 (fun ω α => Z α ω))
    (hw : IntegralDifferentialBasis w)
    (a b₁ b₂ : σ × Fin n → ℝ≥0) :
    matrix_family_bilinear_form (ξ Z w a) (ξ Z w (b₁ + b₂)) = matrix_family_bilinear_form (ξ Z w a) (ξ Z w b₁) + matrix_family_bilinear_form (ξ Z w a) (ξ Z w b₂) := by
  rw [hR.gram Z w a _ int_109 hw, hR.gram Z w a _ int_109 hw, hR.gram Z w a _ int_109 hw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

theorem independent_sum_matrix_estimate {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ξ : local_measure_index W n} {κ : ℝ} {ζ : IndependentSum W n}
    (hR : SumPullbackCompatibility ζ ξ κ) {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
        [Fintype B]
    {Z : A → characteristic_locus → ZMod (p ^ n)} {w : Matrix σ A (witt_vector_ring p)} {top bot : B → σ} {k : ℕ} {N : Fin k → ℤ}
    {s : witt_vector_ring p}
    {a b₁ b₂ : σ × Fin n → ℝ≥0} {c₁ c₂ : weighted_atlas_transform.TranscendentalParameter (weighted_atlas_transform.ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (PrimeLocalAnalysis.padic_matrix_set_transform p) p) W.M}
    (int_109 : siegel_uniformization_1 (fun ω α => Z α ω)) (hw : IntegralDifferentialBasis w) (hinj : Function.Injective (Sum.elim top bot))
    (h₁ : WeightedRowPairData ξ κ Z w top bot N s a b₁ c₁) (h₂ : WeightedRowPairData ξ κ Z w top bot N s a b₂ c₂) :
    matrix_family_bilinear_form c₁ c₂ = ∑ x, ∑ y, (b₁ x : ℝ) * number_field_zeta_condition.sum_100 σ n κ x y * b₂ y := by
  have hlim := (weighted_atlas_transform.TranscendentalParameter.tendsto_specialized_pairing c₁ c₂).comp
    (OnePoint.coe_injective (X := PrimeLocalAnalysis.padic_matrix_set_transform p)).tendsto_cofinite
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [h₁.tangent_finrank_eq_trdeg_of_adjoin_eq_top, h₂.tangent_finrank_eq_trdeg_of_adjoin_eq_top] with t e₁ e₂
  simp only [Function.comp_apply, e₁, e₂]
  exact (hR.gram _ _ _ _ int_109 (modular_prime_congruence_condition.lifted_basis_row_transform hinj _ hw)).symm

end prime_congruence_condition_1

theorem prime_congruence_3 : prime_congruence_condition_1 := by
  intro p _ _ W n ξ κ ζ hR A σ B _ _ _ _ _ Z w top bot k N s a b₁ b₂ c₁ c₂ int_109 hw hinj hN h₁ h₂
  have hfr : ∀ x, IntegralDifferentialBasis (paired_row_transform top bot x w) :=
      fun x => modular_prime_congruence_condition.lifted_basis_row_transform hinj x hw
  have hip := prime_congruence_condition_1.independent_sum_matrix_estimate hR int_109 hw hinj h₁ h₂
  have height_bound_scaled_monomial : ∀ t x, c₁.exi_113 t = ξ Z (paired_row_transform top bot x w) b₁ → c₂.exi_113 t =
      ξ Z (paired_row_transform top bot x w) b₂ →
      (c₁ ⊞₂ c₂).exi_113 t = ξ Z (paired_row_transform top bot x w) (b₁ + b₂) := by
    intro t x e₁ e₂
    rw [weighted_atlas_transform.TranscendentalParameter.fiber_add c₁ c₂ t (le_of_eq (by rw [e₁, e₂, hip, hR.gram _ _ _ _ int_109 (hfr x)])), e₁, e₂,
      hR.add _ _ _ _ int_109 (hfr x)]
  refine ⟨h₁.fin.box h₂.fin, height_bound_scaled_monomial _ _ h₁.fib h₂.fib, ?_, ?_⟩
  · filter_upwards [h₁.tangent_finrank_eq_trdeg_of_adjoin_eq_top, h₂.tangent_finrank_eq_trdeg_of_adjoin_eq_top] with t e₁ e₂ using height_bound_scaled_monomial _ _ e₁ e₂
  · have exists_ad_nilpotent_eigenvector_of_row_pairings : Function.Injective fun v => residue_point_over_closure (N v : ZMod p) := fun u v h =>
      hN (RingHom.injective _ (OnePoint.coe_injective h))
    have hD : ∀ c : weighted_atlas_transform.TranscendentalParameter (weighted_atlas_transform.ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (PrimeLocalAnalysis.padic_matrix_set_transform p) p) W.M,
        weighted_atlas_transform.TranscendentalParameter.PolynomialGrowthFiltration (Finset.univ.map ⟨_, exists_ad_nilpotent_eigenvector_of_row_pairings⟩)
          (Function.extend (fun v => residue_point_over_closure (N v : ZMod p))
            (fun v => ξ Z (paired_row_transform top bot (N v : witt_vector_ring p) w) a) fun _ => 0) c =
        ∑ v, c.estimate_of_single_depth_weight (residue_point_over_closure (N v : ZMod p)) (ξ Z (paired_row_transform top bot (N v : witt_vector_ring p) w) a) - c.coefficient_bound_of_algebraic_independence := by
      intro c
      rw [weighted_atlas_transform.TranscendentalParameter.PolynomialGrowthFiltration, Finset.sum_map]
      refine congrArg (· - c.coefficient_bound_of_algebraic_independence) (Finset.sum_congr rfl fun v _ => ?_)
      exact congrArg (fun y => weighted_atlas_transform.TranscendentalParameter.estimate_of_single_depth_weight _ y c) (exists_ad_nilpotent_eigenvector_of_row_pairings.extend_apply _ (fun _ => 0) v)
    have hsup := weighted_atlas_transform.TranscendentalParameter.growth_superadditive_of_sum (Finset.univ.map ⟨_, exists_ad_nilpotent_eigenvector_of_row_pairings⟩)
      (Function.extend (fun v => residue_point_over_closure (N v : ZMod p))
        (fun v => ξ Z (paired_row_transform top bot (N v : witt_vector_ring p) w) a) fun _ => 0) h₁.fin h₂.fin
    rw [hD, hD, hD] at hsup
    have e₁ := h₁.deg
    have e₂ := h₂.deg
    rw [prime_congruence_condition_1.weighted_edge_functional_add, Finset.sum_congr rfl fun v _ =>
        prime_congruence_condition_1.bilinear_transform_identity hR int_109 (hfr _) a b₁ b₂,
      Finset.sum_add_distrib]
    linarith

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def pair_weight {n : ℕ} (j : Fin n) : Bool × Fin n → ℝ≥0 := fun x =>
  (if x.2 = j then 1 else 0) + if (x.2 : ℕ) + 1 = j then 1 else 0

def witt_row_transform {A : Type} (t : witt_vector_ring p) (w : Matrix Bool A (witt_vector_ring p)) : Matrix Bool A (witt_vector_ring p) :=
  paired_row_transform (fun _ : Unit => false) (fun _ => true) t w

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1

def binary_sum_of_unit_difference : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (n : ℕ) (ζ : IndependentSum W n)
      (ξ : local_measure_index W n) (κ : ℝ),
    SumPullbackCompatibility ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → characteristic_locus → ZMod (p ^ n))
      (w : Matrix Bool A (witt_vector_ring p)) (j : Fin n) (N N' s : witt_vector_ring p), siegel_uniformization_1 (fun ω α => Z α ω) →
          IntegralDifferentialBasis w →
      IsUnit (N - N') →
      ξ Z (witt_row_transform N w) (signed_coordinate_weight_1 j) ⊞₂ ξ Z (witt_row_transform N' w) (signed_coordinate_weight_1 j) =
          ξ Z (witt_row_transform s w) (pair_weight j)

def residue_dist_prime_residue_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (n : ℕ) (ζ : IndependentSum W n)
      (ξ : local_measure_index W n) (κ : ℝ),
    SumPullbackCompatibility ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → characteristic_locus → ZMod (p ^ n))
      (w : Matrix Bool A (witt_vector_ring p)) (j : Fin n), siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w →
      isi_100 (ξ Z w (signed_coordinate_weight_1 j)) ^ 2 = (2 * (j : ℕ) + 1) * κ ∧
      matrix_family_bilinear_form (ξ Z w (signed_coordinate_weight_1 j)) (ξ Z w (pair_weight j)) = 2 * isi_100 (ξ Z w (signed_coordinate_weight_1 j)) ^ 2 - κ ∧
      matrix_family_bilinear_form (ξ Z w (pair_weight j)) (ξ Z w (pair_weight j)) + 4 * isi_100 (ξ Z w (signed_coordinate_weight_1 j)) ^ 2 -
        4 * matrix_family_bilinear_form (ξ Z w (signed_coordinate_weight_1 j)) (ξ Z w (pair_weight j)) = 2 * κ

def residue_dist_le_sqrt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (h z V : W.M.F) (c : ℝ≥0) (κ : ℝ),
    (c + 2) * isi_100 z ^ 2 - κ ≤ matrix_family_bilinear_form h z → dist h V ≤ c * isi_100 z → matrix_family_bilinear_form z V = 2 * isi_100 z ^ 2 - κ →
    matrix_family_bilinear_form V V + 4 * isi_100 z ^ 2 - 4 * matrix_family_bilinear_form z V = 2 * κ → dist h ((c + 2) • z) ≤ √(2 * κ)

def modular_combination_estimate : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (n : ℕ) (ζ : IndependentSum W n)
      (ξ : local_measure_index W n) (κ : ℝ),
    SumPullbackCompatibility ζ ξ κ → local_measure_threshold_condition ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A]
        (Z : A → characteristic_locus → ZMod (p ^ n))
      (w : Matrix Bool A (witt_vector_ring p)) (j : Fin n) (k : ℕ) (N : Fin k → ℤ) (c : Fin k → ℝ≥0)
      (s : witt_vector_ring p),
      siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → Function.Injective (fun v => (N v : ZMod p)) →
      (∀ v, IsUnit (s - (N v : witt_vector_ring p))) → (∀ v, c v ≤ 1) →
      (∑ v, (c v : ℝ)) * isi_100 (ξ Z (witt_row_transform s w) (signed_coordinate_weight_1 j)) ^ 2 - κ ≤
        matrix_family_bilinear_form (perfect_field_interpolant p (fun v => residue_point_over_closure (N v : ZMod p))
                 (fun v => c v • ξ Z (witt_row_transform (N v : witt_vector_ring p) w) (signed_coordinate_weight_1 j))
          (witt_to_projective_point s)) (ξ Z (witt_row_transform s w) (signed_coordinate_weight_1 j))

def modular_prime_condition_9 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (k : ℕ) (N : Fin (k + 2) → ℤ)
      (u : Fin (k + 2) → W.M.F)
    (s : witt_vector_ring p), Function.Injective (fun v => (N v : ZMod p)) →
    dist (perfect_field_interpolant p (fun v => residue_point_over_closure (N v : ZMod p)) u (witt_to_projective_point s)) (u 0 ⊞₂ u 1) ≤ ∑ v : Fin k,
        isi_100 (u v.succ.succ)

def prime_residue_reduction : Prop := binary_sum_of_unit_difference → residue_dist_prime_residue_bound → residue_dist_le_sqrt → modular_combination_estimate → modular_prime_condition_9 →
    prime_reduction_property

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1

namespace residue_dist_prime_residue_bound

variable {n : ℕ}

def paired_residue_bound (κ : ℝ) (a b : Bool × Fin n → ℝ≥0) : ℝ :=
  ∑ x, ∑ y, (a x : ℝ) * sum_100 Bool n κ x y * b y

def bool_coordinate_weight (q : Bool × Fin n) : Bool × Fin n → ℝ≥0 := fun x => if x = q then 1 else 0

theorem paired_residue_bound_add_left (κ : ℝ) (a a' b : Bool × Fin n → ℝ≥0) :
    paired_residue_bound κ (a + a') b = paired_residue_bound κ a b + paired_residue_bound κ a' b := by
  simp only [paired_residue_bound, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]

theorem paired_residue_add_right (κ : ℝ) (a b b' : Bool × Fin n → ℝ≥0) :
    paired_residue_bound κ a (b + b') = paired_residue_bound κ a b + paired_residue_bound κ a b' := by
  simp only [paired_residue_bound, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem paired_residue_bound_eq_mul (κ : ℝ) (q r : Bool × Fin n) :
    paired_residue_bound κ (bool_coordinate_weight q) (bool_coordinate_weight r) = sum_100 Bool n κ q r := by
  simp only [paired_residue_bound, bool_coordinate_weight, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero,
      ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem signed_coordinate_weight_zero (h : 0 < n) : signed_coordinate_weight_1 (⟨0, h⟩ : Fin n) =
    bool_coordinate_weight (false, ⟨0, h⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [signed_coordinate_weight_1, bool_coordinate_weight, Fin.ext_iff]

theorem signed_coordinate_weight_succ {k : ℕ} (h : k + 1 < n) :
    signed_coordinate_weight_1 (⟨k + 1, h⟩ : Fin n) = bool_coordinate_weight (false, ⟨k + 1, h⟩) + bool_coordinate_weight
        (true, ⟨k, by omega⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [signed_coordinate_weight_1, bool_coordinate_weight, Fin.ext_iff]

theorem pair_weight_zero (h : 0 < n) :
    pair_weight (⟨0, h⟩ : Fin n) = bool_coordinate_weight (false, ⟨0, h⟩) + bool_coordinate_weight (true, ⟨0, h⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [pair_weight, bool_coordinate_weight, Fin.ext_iff]

theorem pair_weight_succ {k : ℕ} (h : k + 1 < n) :
    pair_weight (⟨k + 1, h⟩ : Fin n) = (bool_coordinate_weight (false, ⟨k + 1, h⟩) + bool_coordinate_weight
        (true, ⟨k + 1, h⟩)) +
      (bool_coordinate_weight (false, ⟨k, by omega⟩) + bool_coordinate_weight (true, ⟨k, by omega⟩)) := by
  funext ⟨b, i⟩
  cases b <;> simp [pair_weight, bool_coordinate_weight, Fin.ext_iff]

end residue_dist_prime_residue_bound

open residue_dist_prime_residue_bound in
theorem prime_residue_bound_holds : residue_dist_prime_residue_bound := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z w j int_109 hw
  have key : ∀ a b, matrix_family_bilinear_form (ξ Z w a) (ξ Z w b) = paired_residue_bound κ a b := fun a b => hξ.gram Z w a b int_109 hw
  rw [← pairing_self_eq_norm_sq, key, key, key]
  obtain ⟨j, hj⟩ := j
  cases j with
  | zero =>
    rw [signed_coordinate_weight_zero hj, pair_weight_zero hj]
    simp only [paired_residue_bound_add_left, paired_residue_add_right, paired_residue_bound_eq_mul]
    simp [sum_100]
    exact ⟨by ring, by ring⟩
  | succ k =>
    rw [signed_coordinate_weight_succ hj, pair_weight_succ hj]
    simp only [paired_residue_bound_add_left, paired_residue_add_right, paired_residue_bound_eq_mul]
    simp [sum_100]
    exact ⟨by ring, by ring, by ring⟩

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition

end

end

section

open scoped NNReal
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
open Ari_102 MetricCone

namespace residue_dist_le_sqrt

variable {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X]

theorem dist_translated_sum_nonpos {h z V : X} {c : ℝ≥0} {κ : ℝ} (h_loc_20866 : (c + 2) * isi_100 z ^ 2 - κ ≤ matrix_family_bilinear_form h z)
    (h_loc_5717 : dist h V ≤ c * isi_100 z) (hzV : matrix_family_bilinear_form z V = 2 * isi_100 z ^ 2 - κ) : dist h (c • z ⊞₂ V) ≤ 0 := by
  have hy := pairing_box_add_of_opposite h (c • z) V
  rw [matrix_family_bilinear_form_smul_right] at hy
  have hn := norm_add_sq_1 (c • z) V
  rw [gauss_valuation_smul, bilinear_form_smul_left] at hn
  have hsq : dist h V ^ 2 ≤ (c * isi_100 z) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg h_loc_5717 2
  rw [dist_sq_eq_symm_integral] at hsq
  have hd := dist_sq_eq_symm_integral h (c • z ⊞₂ V)
  have hc : (0 : ℝ) ≤ c := c.2
  have hle : dist h (c • z ⊞₂ V) ^ 2 ≤ 0 := by
    rw [hd, hn]; nlinarith
  nlinarith [dist_nonneg (x := h) (y := c • z ⊞₂ V)]

theorem dist_double_eq_sqrt {z V : X} {κ : ℝ} (h_le_4700 : matrix_family_bilinear_form V V + 4 * isi_100 z ^ 2 - 4 * matrix_family_bilinear_form z V = 2 * κ) :
    dist V ((2 : ℝ≥0) • z) = √(2 * κ) := by
  have hd := dist_sq_eq_symm_integral V ((2 : ℝ≥0) • z)
  rw [gauss_valuation_smul, matrix_family_bilinear_form_smul_right, ← pairing_self_eq_norm_sq, matrix_family_pairing_comm V z] at hd
  push_cast at hd
  rw [← Real.sqrt_sq dist_nonneg, hd, ← h_le_4700]
  ring_nf

theorem dist_sum_double_le (z V : X) (c : ℝ≥0) : dist (c • z ⊞₂ V) ((c + 2) • z) ≤
    dist V ((2 : ℝ≥0) • z) := by
  rw [← smul_add_smul_same c 2 z]
  simpa using dist_translate_scaled_sum (c • z) V (c • z) ((2 : ℝ≥0) • z)

end residue_dist_le_sqrt

theorem residue_distance_bound_1 : residue_dist_le_sqrt := by
  intro p _ _ W h z V c κ h_loc_20866 h_loc_5717 hzV h_le_4700
  calc dist h ((c + 2) • z) ≤ dist h (c • z ⊞₂ V) + dist (c • z ⊞₂ V) ((c + 2) • z) :=
        dist_triangle _ _ _
    _ ≤ 0 + dist V ((2 : ℝ≥0) • z) :=
        add_le_add (residue_dist_le_sqrt.dist_translated_sum_nonpos h_loc_20866 h_loc_5717 hzV) (residue_dist_le_sqrt.dist_sum_double_le z V c)
    _ = √(2 * κ) := by rw [zero_add, residue_dist_le_sqrt.dist_double_eq_sqrt h_le_4700]

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition

end

end
