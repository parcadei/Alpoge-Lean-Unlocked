import P.IndependentSumMatrixEstimate_M60458

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1

namespace binary_sum_of_unit_difference

variable {p : ℕ} [Fact p.Prime]

def witt_matrix_action {A : Type} (a b c d : witt_vector_ring p) (w : Matrix Bool A (witt_vector_ring p)) : Matrix Bool A (witt_vector_ring p) :=
  fun α l => if α then c * w false l + d * w true l else a * w false l + b * w true l

theorem witt_row_transform_eq_matrix_action {A : Type} (t : witt_vector_ring p) (w : Matrix Bool A (witt_vector_ring p)) :
    witt_row_transform t w = witt_matrix_action 1 t 0 1 w := by
  funext α l
  cases α <;> simp [witt_row_transform, paired_row_transform, witt_matrix_action]

theorem lifted_basis_matrix_action {A : Type} {w : Matrix Bool A (witt_vector_ring p)} (hw : IntegralDifferentialBasis w) {a b c d : witt_vector_ring p}
    (h : IsUnit (a * d - b * c)) : IntegralDifferentialBasis (witt_matrix_action a b c d w) := by
  have h0 : a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0 ≠ 0 := by
    have := (h.map (WittVector.constantCoeff (p := p) (R := PrimeLocalAnalysis.padic_matrix_set_transform p))).ne_zero
    simpa [map_sub, map_mul] using this
  unfold IntegralDifferentialBasis at hw ⊢
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have key := hw (fun α => if α then g true * d.coeff 0 + g false * b.coeff 0
      else g true * c.coeff 0 + g false * a.coeff 0) (by
    funext l
    have := congr_fun hg l
    simp only [Fintype.sum_bool, witt_matrix_action, WittVector.add_coeff_zero, WittVector.mul_coeff_zero,
        Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ite_true, Bool.false_eq_true, ite_false] at this ⊢
    linear_combination this)
  have shifted_commutator_sandwich_eq_zero := key true
  have mul_106 := key false
  simp only [ite_true, Bool.false_eq_true, ite_false] at shifted_commutator_sandwich_eq_zero mul_106
  intro α
  cases α
  · have e : g false * (a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0) = 0 := by
      linear_combination d.coeff 0 * mul_106 - c.coeff 0 * shifted_commutator_sandwich_eq_zero
    exact (mul_eq_zero.mp e).resolve_right h0
  · have e : g true * (a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0) = 0 := by
      linear_combination a.coeff 0 * shifted_commutator_sandwich_eq_zero - b.coeff 0 * mul_106
    exact (mul_eq_zero.mp e).resolve_right h0

variable {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : IndependentSum W n} {ξ : local_measure_index W n} {κ : ℝ}
  {A : Type} [Fintype A] [DecidableEq A] {Z : A → characteristic_locus → ZMod (p ^ n)}

theorem sum_pullback_orthogonality (hξ : SumPullbackCompatibility ζ ξ κ) (int_109 : siegel_uniformization_1 (fun ω α => Z α ω))
    {M M' : Matrix Bool A (witt_vector_ring p)}
    (hM : IntegralDifferentialBasis M) (a : Bool × Fin n → ℝ≥0) (α γ : Bool) (χ : witt_vector_ring p) (hαγ : α ≠ γ)
    (h_loc_9611 : ∀ m, norm_kronecker_eq_mul (fun i => a (α, i)) m ≤ norm_kronecker_eq_mul (fun i => a (γ, i)) m)
    (hM' : M' = M.updateRow α (M α + χ • M γ)) : ξ Z M a = ξ Z M' a := by
  subst hM'
  have := hξ.finite_polynomial_system_estimate Z M a α γ 0 χ hαγ int_109 hM (fun m => by simpa using h_loc_9611 m)
  simpa only [pow_zero, one_mul] using this.symm

theorem siegel_row_unit_scaling (hξ : SumPullbackCompatibility ζ ξ κ) (int_109 : siegel_uniformization_1 (fun ω α => Z α ω))
    {M M' : Matrix Bool A (witt_vector_ring p)}
    (hM : IntegralDifferentialBasis M) (a : Bool × Fin n → ℝ≥0) (u : Bool → witt_vector_ring p) (hu : ∀ α, IsUnit (u α))
    (hM' : M' = Matrix.of fun α l => u α * M α l) : ξ Z M' a = ξ Z M a := by
  subst hM'
  exact hξ.unit Z M a u int_109 hM hu

theorem signed_weight_norm_le (j : Fin n) (m : ℕ) :
    norm_kronecker_eq_mul (fun i => signed_coordinate_weight_1 j (true, i)) m ≤ norm_kronecker_eq_mul (fun i => signed_coordinate_weight_1 j (false, i)) m := by
  have hr : norm_kronecker_eq_mul (fun i => signed_coordinate_weight_1 j (false, i)) m = if m ≤ (j : ℕ) then 1 else 0 := by
    unfold norm_kronecker_eq_mul signed_coordinate_weight_1
    rw [Fintype.sum_eq_single j (fun i hi => by simp [hi])]
    simp
  rw [hr]
  unfold norm_kronecker_eq_mul signed_coordinate_weight_1
  by_cases hj : (j : ℕ) = 0
  · rw [Finset.sum_eq_zero (fun i _ => by simp; omega)]
    exact zero_le
  · rw [Fintype.sum_eq_single (⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ : Fin n) (fun i hi => ?_)]
    · simp only
      split_ifs <;> first | rfl | exact zero_le | omega
    · have : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp; omega))
      simp [this]

theorem witt_row_weight_eq_matrix_action (hξ : SumPullbackCompatibility ζ ξ κ) (int_109 : siegel_uniformization_1 (fun ω α => Z α ω))
    {w : Matrix Bool A (witt_vector_ring p)}
    (hw : IntegralDifferentialBasis w) (j : Fin n) {N N' : witt_vector_ring p} (h : IsUnit (N' - N)) :
    ξ Z (witt_row_transform N w) (signed_coordinate_weight_1 j) = ξ Z (witt_matrix_action 1 N 1 N' w) (signed_coordinate_weight_1 j) := by
  set χ : witt_vector_ring p := ↑h.unit⁻¹
  have hχ : χ * (N' - N) = 1 := h.val_inv_mul
  have h_loc_1778 : IsUnit χ := h.unit⁻¹.isUnit
  rw [witt_row_transform_eq_matrix_action]
  calc ξ Z (witt_matrix_action 1 N 0 1 w) (signed_coordinate_weight_1 j) = ξ Z (witt_matrix_action 1 N χ (χ * N') w) (signed_coordinate_weight_1 j) :=
        sum_pullback_orthogonality (M := witt_matrix_action 1 N 0 1 w) hξ int_109 (lifted_basis_matrix_action hw (by simp)) _ true false χ
            (by decide)
          (signed_weight_norm_le j) (by
            funext α l
            cases α
            · simp [witt_matrix_action, Matrix.updateRow_apply]
            · simp [witt_matrix_action, Matrix.updateRow_apply]
              linear_combination (w true l) * hχ)
    _ = ξ Z (witt_matrix_action 1 N 1 N' w) (signed_coordinate_weight_1 j) :=
        siegel_row_unit_scaling (M := witt_matrix_action 1 N 1 N' w) hξ int_109
            (lifted_basis_matrix_action hw (by convert h using 1; ring)) _ (fun α => if α then χ else 1)
          (fun α => by cases α <;> simp [h_loc_1778])
          (by
            funext α l
            cases α
            · simp [witt_matrix_action]
            · simp [witt_matrix_action]
              ring)

theorem coordinate_weight_swap (hξ : SumPullbackCompatibility ζ ξ κ) (int_109 : siegel_uniformization_1 (fun ω α => Z α ω))
    {w : Matrix Bool A (witt_vector_ring p)}
    {N N' : witt_vector_ring p} (hM : IntegralDifferentialBasis (witt_matrix_action 1 N 1 N' w)) (a : Bool × Fin n → ℝ≥0) :
    ξ Z (witt_matrix_action 1 N' 1 N w) a = ξ Z (witt_matrix_action 1 N 1 N' w) fun q => a (!q.1, q.2) := by
  have e := hξ.sub Z (witt_matrix_action 1 N 1 N' w) ⟨(! ·), Bool.not_injective⟩
      (fun q => a (!q.1, q.2)) int_109 hM
    (fun q hq => absurd ⟨!q.1, by simp⟩ hq)
  rw [e]
  have hsub : (witt_matrix_action 1 N 1 N' w).submatrix (⟨(! ·), Bool.not_injective⟩ : Bool ↪ Bool) id =
      witt_matrix_action 1 N' 1 N w := by
    funext α l
    cases α <;> simp [witt_matrix_action]
  rw [hsub]
  congr 1
  funext q
  simp

theorem signed_weight_add_flip (j : Fin n) :
    (signed_coordinate_weight_1 j + fun q => signed_coordinate_weight_1 j (!q.1, q.2)) = pair_weight j := by
  funext q
  rcases q with ⟨α, i⟩
  cases α <;> simp [signed_coordinate_weight_1, pair_weight, add_comm]

theorem pair_weight_invariant (hξ : SumPullbackCompatibility ζ ξ κ) (int_109 : siegel_uniformization_1 (fun ω α => Z α ω))
    {w : Matrix Bool A (witt_vector_ring p)}
    (hw : IntegralDifferentialBasis w) (j : Fin n) {N N' : witt_vector_ring p} (h : IsUnit (N' - N)) (s : witt_vector_ring p) :
    ξ Z (witt_matrix_action 1 N 1 N' w) (pair_weight j) = ξ Z (witt_row_transform s w) (pair_weight j) := by
  rw [witt_row_transform_eq_matrix_action]
  calc ξ Z (witt_matrix_action 1 N 1 N' w) (pair_weight j) = ξ Z (witt_matrix_action 1 N 0 (N' - N) w) (pair_weight j) :=
        sum_pullback_orthogonality (M := witt_matrix_action 1 N 1 N' w) hξ int_109
            (lifted_basis_matrix_action hw (by convert h using 1; ring)) _ true
          false (-1) (by decide) (fun _ => le_rfl) (by
            funext α l
            cases α
            · simp [witt_matrix_action, Matrix.updateRow_apply]
            · simp [witt_matrix_action, Matrix.updateRow_apply]
              ring)
    _ = ξ Z (witt_matrix_action 1 N 0 1 w) (pair_weight j) :=
        siegel_row_unit_scaling (M := witt_matrix_action 1 N 0 1 w) hξ int_109 (lifted_basis_matrix_action hw (by simp)) _
          (fun α => if α then N' - N else 1) (fun α => by cases α <;> simp [h]) (by
            funext α l
            cases α
            · simp [witt_matrix_action]
            · simp [witt_matrix_action])
    _ = ξ Z (witt_matrix_action 1 s 0 1 w) (pair_weight j) :=
        sum_pullback_orthogonality (M := witt_matrix_action 1 N 0 1 w) hξ int_109
            (lifted_basis_matrix_action hw (by simp)) _ false true (s - N)
          (by decide) (fun _ => le_rfl) (by
            funext α l
            cases α
            · simp [witt_matrix_action, Matrix.updateRow_apply]
              ring
            · simp [witt_matrix_action, Matrix.updateRow_apply])

end binary_sum_of_unit_difference

open binary_sum_of_unit_difference in
theorem binary_sum_of_unit_difference_1 : binary_sum_of_unit_difference := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z w j N N' s int_109 hw h
  have h' : IsUnit (N' - N) := by simpa using h.neg
  have hM : IntegralDifferentialBasis (witt_matrix_action 1 N 1 N' w) := lifted_basis_matrix_action hw (by convert h' using 1; ring)
  rw [witt_row_weight_eq_matrix_action hξ int_109 hw j h', witt_row_weight_eq_matrix_action hξ int_109 hw j h, coordinate_weight_swap hξ int_109 hM,
      ← hξ.add Z _ _ _ int_109 hM,
    signed_weight_add_flip, pair_weight_invariant hξ int_109 hw j h' s]

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1

private theorem perfect_field_interpolant_injective_case {p : ℕ} [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) {k : ℕ}
    {N : Fin (k + 2) → OnePoint (AlgebraicClosure (ZMod p))} (hN : Function.Injective N)
    (a b : W.M.F)
    (s : OnePoint (AlgebraicClosure (ZMod p))) :
    perfect_field_interpolant p N (Fin.cons a (Fin.cons b 0) : Fin (k + 2) → W.M.F) s = a ⊞₂ b := by
  classical
  have hei_103 : N 0 ≠ N 1 := hN.ne (by simp)
  unfold perfect_field_interpolant
  refine (PrimeLocalAnalysis.finite_point_modification_stable p _ s (N := {N 0, N 1}) ?_ ?_).trans ?_
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro w hw hw'
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'
    rw [hN.extend_apply]
    refine Fin.cases (fun h => absurd rfl h.1) (fun i h => ?_) v hw'
    exact Fin.cases (fun h' => absurd rfl h'.2) (fun j _ => rfl) i h
  · refine (PrimeLocalAnalysis.finite_modification_pair p _ s hei_103).trans ?_
    rw [hN.extend_apply, hN.extend_apply]
    rfl

private theorem dist_interpolant_le_sum {p : ℕ} [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) {k : ℕ}
    {N : Fin k → OnePoint (AlgebraicClosure (ZMod p))} (hN : Function.Injective N)
    (z z' : Fin k → W.M.F)
    (s : OnePoint (AlgebraicClosure (ZMod p))) :
    dist (perfect_field_interpolant p N z s) (perfect_field_interpolant p N z' s) ≤ ∑ v, dist (z v) (z' v) := by
  classical
  unfold perfect_field_interpolant
  refine (PrimeLocalAnalysis.dist_finite_modification_le p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hN.injOn]
  simp only [hN.extend_apply]

theorem dist_perfect_field_interpolant_le_tail_sum : modular_prime_condition_9 := by
  intro p _ _ W k N u s hN
  have hK : Function.Injective (fun v => residue_point_over_closure (N v : ZMod p)) := fun v w h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  set u' : Fin (k + 2) → W.M.F := Fin.cons (u 0) (Fin.cons (u 1) 0)
  have h_loc_7251 := perfect_field_interpolant_injective_case W hK (u 0) (u 1) (witt_to_projective_point s)
  calc dist (perfect_field_interpolant p (fun v => residue_point_over_closure (N v : ZMod p)) u (witt_to_projective_point s)) (u 0 ⊞₂ u 1)
      = dist (perfect_field_interpolant p (fun v => residue_point_over_closure (N v : ZMod p)) u (witt_to_projective_point s))
          (perfect_field_interpolant p (fun v => residue_point_over_closure (N v : ZMod p)) u' (witt_to_projective_point s)) := by rw [h_loc_7251]
    _ ≤ ∑ v, dist (u v) (u' v) := dist_interpolant_le_sum W hK u u' _
    _ = ∑ v : Fin k, MetricCone.isi_100 (u v.succ.succ) := by
      simp [Fin.sum_univ_succ, u', MetricCone.isi_100]

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1

namespace prime_residue_reduction

variable {p : ℕ} [Fact p.Prime] {A : Type}

theorem transformed_constant_coeff (t : witt_vector_ring p) (w : Matrix Bool A (witt_vector_ring p)) (α : Bool) (l : A) :
    (witt_row_transform t w α l).coeff 0 =
      (w α l).coeff 0 + if α = false then t.coeff 0 * (w true l).coeff 0 else 0 := by
  cases α <;> simp [witt_row_transform, paired_row_transform, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]

theorem row_transform_preserves_basis (t : witt_vector_ring p) {w : Matrix Bool A (witt_vector_ring p)} (hw : IntegralDifferentialBasis w) :
    IntegralDifferentialBasis (witt_row_transform t w) := by
  unfold IntegralDifferentialBasis at *
  rw [Fintype.linearIndependent_iff] at *
  intro g hg
  have key := hw (fun α => if α then g true + g false * t.coeff 0 else g false) (by
    rw [Fintype.sum_bool] at hg ⊢
    funext l
    have e := congrFun hg l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        transformed_constant_coeff] at e ⊢
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero] at e ⊢
    linear_combination e)
  have h0 : g false = 0 := by simpa using key false
  have h1 : g true = 0 := by simpa [h0] using key true
  intro i
  cases i <;> assumption

theorem is_unit_sub_of_distinct_residues {a b : ℤ} (h : (a : ZMod p) ≠ (b : ZMod p)) :
    IsUnit ((a : witt_vector_ring p) - (b : witt_vector_ring p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_sub, map_intCast, map_intCast]
  intro e
  apply h
  have e' : algebraMap (ZMod p) (PrimeLocalAnalysis.padic_matrix_set_transform p) (a : ZMod p) =
      algebraMap (ZMod p) (PrimeLocalAnalysis.padic_matrix_set_transform p) (b : ZMod p) := by
    simpa [sub_eq_zero] using e
  exact (algebraMap (ZMod p) (PrimeLocalAnalysis.padic_matrix_set_transform p)).injective e'

end prime_residue_reduction

open prime_residue_reduction

theorem prime_residue_reduction_2 : prime_residue_reduction := by
  intro h_loc_6447 h_loc_12706 h_loc_18719 h_arg_14038 h_arg_4075 p _ _ W n ζ ξ κ _ _ _ _ hne_107 intermediate_field_matrix_2 A _ _ Z w j k N c s int_109 hw
      hinj hunit
    hc0 hc1 hcle
  show dist (perfect_field_interpolant p (fun v => residue_point_over_closure (N v : ZMod p))
      (fun v => c v • ξ Z (witt_row_transform (N v : witt_vector_ring p) w) (signed_coordinate_weight_1 j))
      (witt_to_projective_point s)) ((∑ v, c v) • ξ Z (witt_row_transform s w) (signed_coordinate_weight_1 j)) ≤ √(2 * κ)
  have hframe : ∀ t : witt_vector_ring p, IntegralDifferentialBasis (witt_row_transform t w) := fun t => row_transform_preserves_basis t hw
  have h_loc_6445 : ∀ v, isi_100 (ξ Z (witt_row_transform (N v : witt_vector_ring p) w) (signed_coordinate_weight_1 j)) =
      isi_100 (ξ Z (witt_row_transform s w) (signed_coordinate_weight_1 j)) := by
    intro v
    have h1 := (h_loc_12706 p W n ζ ξ κ hne_107 Z (witt_row_transform (N v : witt_vector_ring p) w) j int_109 (hframe _)).1
    have h2 := (h_loc_12706 p W n ζ ξ κ hne_107 Z (witt_row_transform s w) j int_109 (hframe s)).1
    exact (pow_left_inj₀ (MetricCone.matrix_norm_nonneg _) (MetricCone.matrix_norm_nonneg _) two_ne_zero).1 (h1.trans h2.symm)
  obtain ⟨-, g2, lift_compatibility_of_intertwining⟩ := h_loc_12706 p W n ζ ξ κ hne_107 Z (witt_row_transform s w) j int_109 (hframe s)
  have eva_108 : (N 0 : ZMod p) ≠ (N 1 : ZMod p) := fun e => by
    have := congrArg Fin.val (hinj e)
    simp at this
  have h_loc_7251 := h_loc_6447 p W n ζ ξ κ hne_107 Z w j (N 0) (N 1) s int_109 hw (is_unit_sub_of_distinct_residues eva_108)
  have h_loc_1188 := h_arg_4075 p W k N (fun v =>
      c v • ξ Z (witt_row_transform (N v : witt_vector_ring p) w) (signed_coordinate_weight_1 j)) s hinj
  simp only [hc0, hc1, one_smul, h_loc_7251, MetricCone.gauss_valuation_smul, h_loc_6445] at h_loc_1188
  rw [← Finset.sum_mul] at h_loc_1188
  have h_loc_11649 := h_arg_14038 p W n ζ ξ κ hne_107 intermediate_field_matrix_2 Z w j (k + 2) N c s int_109 hw hinj hunit hcle
  have hsum : ∑ v, c v = (∑ v : Fin k, c v.succ.succ) + 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one, hc0, hc1]
    ring
  have h_mem_1513 : ∑ v, (c v : ℝ) = ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2 := by
    rw [← NNReal.coe_sum, hsum]
    push_cast
    ring
  rw [h_mem_1513] at h_loc_11649
  rw [hsum]
  exact h_loc_18719 p W _ _ _ _ κ h_loc_11649 (by exact_mod_cast h_loc_1188) g2 lift_compatibility_of_intertwining

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition

end

end
