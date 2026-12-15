import P.PadicComplexValuation_M73946
import P.ExistsChartForParameterFiber_M13102
import P.ExistsLimitPolynomialSystem_M24861
import P.ExistsSimultaneousValuationWitness_M65830

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H.U.AffineLieDomainMap
open Matrix Complex SiegelGeometry.scalar_extension_condition_1 SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1
open MvPolynomial (aeval)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open SiegelGeometry.weighted_degree_sequence_condition (preserves_tagged_data)
open is_admissible_matrix.galois_equivariant_correspondence_growth (ht DifferentialHeightData)
open ArithmeticMatrix.R (PadicComplexValuation)
open NumberField finite_scale_index.H.ValuedFieldIntegration Height Module

abbrev lie_coordinate_transform (O : ValuationSubring ℂ) : Prop := ∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1
theorem exists_adjoin_coeffs_of_valuation_cover {O : ValuationSubring ℂ} {N : ℕ} (h : ¬ O.valuation (N : ℂ) < 1) : O.valuation (N : ℂ) = 1 :=
  le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O N)) (not_lt.1 h)
theorem valuation_nat_eq_one_of_comap_eq {k : Equ_100} {O O' : ValuationSubring ℂ} (h : O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ)) {N : ℕ}
    (e : O.valuation (N : ℂ) = 1) : O'.valuation (N : ℂ) = 1 := by
  have := (SiegelGeometry.ArithmeticMatrixTheory.comap_valuation_eq_iff O (algebraMap k ℂ) (N : k) 1).2 (by simpa using e)
  rw [← h, SiegelGeometry.ArithmeticMatrixTheory.comap_valuation_eq_iff] at this
  simpa using this
def coordinate_valuation_1 (k : Equ_100) (x : k) (A : ℕ) : PadicComplexValuation := fun O =>
  ∃ π : k, O.valuation (π : ℂ) < 1 ∧ O.valuation (x : ℂ) ≤ O.valuation (π : ℂ) ^ A
def finite_feature_condition (η : ℝ) (x : ℂ) : Prop := ∀ (k : Equ_100) [NumberField k] (a : k), (a : ℂ) = x → logHeight₁ a ≤ finrank ℚ k * η
section
variable {k : Equ_100} [NumberField k]
theorem number_field_finrank_pos : (0 : ℝ) < finrank ℚ k := Nat.cast_pos.2 finrank_pos
theorem differential_height_data_mono {P Q : PadicComplexValuation} {t t' : ℝ} (h : DifferentialHeightData k P t) (i : ∀ O, Q O → P O) (le : t ≤ t') : DifferentialHeightData k Q t' := fun S hS =>
  (h S fun v wed_100 => (hS v wed_100).imp fun O x => ⟨i O x.1, x.2⟩).trans (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _))
theorem height_zero_of_empty_predicate (wt : is_admissible_matrix.galois_equivariant_correspondence_growth.FiniteVariableFamily) {Q : PadicComplexValuation} (h : ∀ O, ¬ Q O) : DifferentialHeightData k Q 0 :=
  (wt k).1 Empty ∅ (·.elim) (·.elim) Q (·.elim) fun O _ q => (h O q).elim
theorem differential_height_nat_cast (wt : is_admissible_matrix.galois_equivariant_correspondence_growth.FiniteVariableFamily) {N : ℕ} (h : 0 < N) : DifferentialHeightData k (fun O => O.valuation (N : ℂ) < 1) N :=
  differential_height_data_mono ((wt k).2.1 N h) (fun _ => id) (Real.log_le_self N.cast_nonneg)
theorem exi_138 (wt : is_admissible_matrix.galois_equivariant_correspondence_growth.FiniteVariableFamily) {k' : Equ_100} [NumberField k'] {x : k'} {A e : ℕ} {H : ℝ} (le : k ≤ k') (r : finrank ℚ k' ≤ e * finrank ℚ k)
    (exists_preimage_of_mem_degree_zero : 0 < A) (x0 : x ≠ 0) (h : logHeight₁ x ≤ finrank ℚ k' * H) : DifferentialHeightData k (coordinate_valuation_1 k' x A) (e * H / A) :=
  differential_height_data_mono (((wt k).2.2.2 k' _ _ e le).2 r ((wt k').2.2.1 x A x0 exists_preimage_of_mem_degree_zero)) (fun _ => id) (by
    have := (div_le_iff₀' number_field_finrank_pos).2 h
    rw [mul_div_assoc]; gcongr)
variable (k) in
def LatticeSpanningWitness (W : PadicComplexValuation → Prop) (n : ℕ) (b : ℝ) (𝒬 : PadicComplexValuation) : Prop :=
  ∃ ℱ : Finset PadicComplexValuation, ℱ.card ≤ n ∧ DifferentialHeightData k (fun O => 𝒬 O ∧ ∀ s ∈ ℱ, ¬ s O) b ∧ ∀ s ∈ ℱ, W s
namespace LatticeSpanningWitness
variable {W W' : PadicComplexValuation → Prop} {n n' : ℕ} {b b' : ℝ} {𝒬 : PadicComplexValuation}
theorem tendsto_of_flat_valuation_transfer (wt : is_admissible_matrix.galois_equivariant_correspondence_growth.FiniteVariableFamily) (h : W 𝒬) : LatticeSpanningWitness k W 1 0 𝒬 :=
  ⟨{𝒬}, by simp, height_zero_of_empty_predicate wt fun O a => a.2 _ (Finset.mem_singleton_self _) a.1, by simpa⟩
theorem mono (h : LatticeSpanningWitness k W n b 𝒬) (w : ∀ s, W s → W' s) (e : n ≤ n') (f : b ≤ b') : LatticeSpanningWitness k W' n' b' 𝒬 :=
  let ⟨F, x, y, z⟩ := h; ⟨F, x.trans e, differential_height_data_mono y (fun _ => id) f, fun s a => w s (z s a)⟩
theorem homogeneous_ideal_linear_specialization (wt : is_admissible_matrix.galois_equivariant_correspondence_growth.FiniteVariableFamily) {ι : Type} [Fintype ι] (R : ι → PadicComplexValuation) (exi_122 : 0 ≤ b) (h : ∀ O, lie_coordinate_transform O → 𝒬 O → ∃ i, R i O)
    (o : ∀ i, (∃ O, R i O) → LatticeSpanningWitness k W n b (R i)) : LatticeSpanningWitness k W (Fintype.card ι * n) (Fintype.card ι * b) 𝒬 := by
  classical
  choose F x y z using fun i => show LatticeSpanningWitness k W n b (R i) from (em _).elim (o i) fun e =>
    ⟨∅, Nat.zero_le _, differential_height_data_mono (height_zero_of_empty_predicate wt (not_exists.1 e)) (fun _ a => a.1) exi_122, by simp⟩
  exact ⟨Finset.univ.biUnion F, Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun i _ => x i).trans (by simp)),
    differential_height_data_mono ((wt k).1 ι Finset.univ _ (fun _ => b) _ (fun i _ => y i) fun O p a => (h O p a.1).imp fun i d => ⟨Finset.mem_univ i, d,
      fun s c => a.2 s (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, c⟩)⟩) (fun _ => id) (by simp),
    fun s a => let ⟨i, _, c⟩ := Finset.mem_biUnion.1 a; z i s c⟩
theorem lattice_spanning_witness_of_partition (wt : is_admissible_matrix.galois_equivariant_correspondence_growth.FiniteVariableFamily) {R : PadicComplexValuation} (o : DifferentialHeightData k R b) (o' : LatticeSpanningWitness k W n b' fun O => 𝒬 O ∧ ¬ R O) : LatticeSpanningWitness k W n (b + b') 𝒬 :=
  let ⟨F, x, y, z⟩ := o'
  ⟨F, x, differential_height_data_mono ((wt k).1 Bool Finset.univ (cond · R fun O => (𝒬 O ∧ ¬ R O) ∧ ∀ s ∈ F, ¬ s O) (cond · b b')
    (fun O => 𝒬 O ∧ ∀ s ∈ F, ¬ s O) (fun t _ => by cases t; exacts [y, o]) fun O _ a => (em (R O)).elim
      (fun r => ⟨true, Finset.mem_univ _, r⟩) fun r => ⟨false, Finset.mem_univ _, ⟨a.1, r⟩, a.2⟩) (fun _ => id) (by simp), z⟩
end LatticeSpanningWitness

theorem normalized_coordinate_ratio (h0 : is_admissible_matrix.galois_equivariant_correspondence_growth.integral_differential_tensor_lattice) (x : k) : is_admissible_matrix.galois_equivariant_correspondence_growth.complex_vector_height ![(x : ℂ), 1] = logHeight₁ x / finrank ℚ k :=
  ((h0.1 _ _).1 _ ⟨k, inferInstance, ![x, 1], 1, one_ne_zero, fun c => by simpa using congrFun c 1,
    fun i => by fin_cases i <;> simp, by rw [div_mul_cancel₀ _ number_field_finrank_pos.ne', logHeight₁_eq_logHeight]⟩).1
theorem number_field_extension_of_idempotents (h0 : is_admissible_matrix.galois_equivariant_correspondence_growth.integral_differential_tensor_lattice) {κ : Type} [Fintype κ] (ξ : κ → k) (i : κ) (σ : ℂ ≃+* ℂ) : finite_feature_condition (ht ξ) (σ (ξ i)) := fun k' _ a e => by
  have := (h0.1 _ ![(ξ i : ℂ), 1]).2.2.1 σ
  rw [show (fun j => σ (![(ξ i : ℂ), 1] j)) = ![(a : ℂ), 1] from funext fun j => by fin_cases j <;> simp [e], normalized_coordinate_ratio h0, normalized_coordinate_ratio h0] at this
  exact (div_le_iff₀' number_field_finrank_pos).1 (this.trans_le (div_le_div_of_nonneg_right (Finset.single_le_sum (f := fun i => logHeight₁ (ξ i))
    (fun _ _ => zero_le_logHeight₁ _) (Finset.mem_univ i)) number_field_finrank_pos.le))
theorem tuple_height_nonneg_1 {κ : Type} [Fintype κ] (y : κ → k) : 0 ≤ ht y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _) number_field_finrank_pos.le
theorem pointed_extension_bound {m : ℕ} {y : Fin m → k} {H b : ℝ} (h : ∀ i, logHeight₁ (y i) ≤ H) (e : m * H ≤ finrank ℚ k * b) : ht y ≤ b :=
  (div_le_iff₀' number_field_finrank_pos).2 ((Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans (by simpa using e))
theorem log_height_add_le_of_finrank_le {H : ℝ} (d : (finrank ℚ k : ℝ) ≤ H) (x y : k) : logHeight₁ (x + y) ≤ logHeight₁ x + logHeight₁ y + H := by
  have a := logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at a
  have := mul_le_of_le_one_right (number_field_finrank_pos (k := k)).le (show Real.log 2 ≤ 1 by have := Real.log_two_lt_d9; linarith)
  linarith
theorem log_height_eval_le_2 {H : ℝ} (d : (finrank ℚ k : ℝ) ≤ H) (b : k) (n : ℕ) : ∀ c : ℕ → k, (∀ i ≤ n, logHeight₁ (c i) ≤ H) →
    logHeight₁ (∑ i ∈ Finset.range (n + 1), c i * b ^ i) ≤ n * logHeight₁ b + (2 * n + 1) * H := by
  induction n with
  | zero => intro c h; simpa using h 0 le_rfl
  | succ n ih =>
    intro c h
    have := ih (fun i => c (i + 1)) fun i a => h _ (Nat.succ_le_succ a)
    simp only [Finset.sum_range_succ' _ (n + 1), pow_zero, mul_one, pow_succ b, ← mul_assoc, ← Finset.sum_mul]
    generalize ∑ i ∈ Finset.range (n + 1), c (i + 1) * b ^ i = S at this ⊢
    push_cast
    linarith [log_height_add_le_of_finrank_le d (S * b) (c 0), logHeight₁_mul_le S b, h 0 (Nat.zero_le _)]
end
def Adj_101 (κ : Type) : Subring (MvPolynomial κ ℤ) where
  carrier := {f | ∃ g : ℕ, ∀ (k : Equ_100) [NumberField k] (u : κ → k) (H : ℝ), (finrank ℚ k : ℝ) ≤ H → (∀ c, logHeight₁ (u c) ≤ H) →
    logHeight₁ (aeval u f) ≤ g * H}
  mul_mem' := fun ⟨g, a⟩ ⟨g', b⟩ => ⟨g + g', fun k _ u H d h => by
    rw [map_mul, Nat.cast_add, add_mul]; exact (logHeight₁_mul_le _ _).trans (add_le_add (a k u H d h) (b k u H d h))⟩
  one_mem' := ⟨0, fun k _ u H d h => by simp⟩
  add_mem' := fun ⟨g, a⟩ ⟨g', b⟩ => ⟨g + g' + 1, fun k _ u H d h => by
    rw [map_add]; push_cast; exact (log_height_add_le_of_finrank_le d _ _).trans (by linarith [a k u H d h, b k u H d h])⟩
  zero_mem' := ⟨0, fun k _ u H d h => by simp⟩
  neg_mem' := fun ⟨g, a⟩ => ⟨g, fun k _ u H d h => by rw [map_neg, logHeight₁_neg]; exact a k u H d h⟩
theorem mem_adjoint_orbit_approximation_1 {κ : Type} (f : MvPolynomial κ ℤ) : f ∈ Adj_101 κ := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [eq_intCast]; exact intCast_mem _ a
  | add p q a b => exact add_mem a b
  | mul_X p i a => exact mul_mem a ⟨1, fun k _ u H d h => by simpa using h i⟩
theorem exists_log_height_bound_of_monic {κ : Type} {q : Polynomial (MvPolynomial κ ℤ)} (hq : q.Monic) : ∃ g : ℕ, ∀ (k : Equ_100) [NumberField k] (u : κ → k) (b : k)
    (H : ℝ), (finrank ℚ k : ℝ) ≤ H → (∀ c, logHeight₁ (u c) ≤ H) → q.eval₂ (eval_int_mv_polynomial u) b = 0 → logHeight₁ b ≤ g * H := by
  choose g hg using fun i => mem_adjoint_orbit_approximation_1 (q.coeff i)
  obtain ⟨G, hG⟩ : ∃ G, ∀ i < q.natDegree, g i ≤ G :=
    ⟨(Finset.range q.natDegree).sup g, fun i a => Finset.le_sup (Finset.mem_range.2 a)⟩
  refine ⟨(2 * q.natDegree + 1) * (G + 1), fun k _ u b H d h e => ?_⟩
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hq.coeff_natDegree, map_one, one_mul] at e
  generalize q.natDegree = n at hG e ⊢
  rcases n with _ | n
  · simp at e
  have H0 := (number_field_finrank_pos.trans_le d).le
  have period_function_space := mul_nonneg G.cast_nonneg H0
  have := log_height_eval_le_2 (H := (G + 1) * H) (by linarith) b n (fun i => eval_int_mv_polynomial u (q.coeff i)) fun i a => (hg i k u H d h).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (hG i (Nat.lt_succ_of_le a)).trans (Nat.le_succ G)) H0)
  rw [eq_neg_of_add_eq_zero_left e, logHeight₁_neg, logHeight₁_pow] at this
  push_cast at this ⊢
  linarith

variable {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) (ζ : ℂ) (m₀ m c : ℕ)
def SubspaceDivisorData (B : ℕ) (η : ℝ) (k : Equ_100) (y : complex_coordinate_condition D.n ℝ) (s : PadicComplexValuation) : Prop :=
  ∃ (I : PairedCoordinateIndices C m) (x : _) (k' : Equ_100) (_ : NumberField k') (y' : Fin m → k'), k ≤ k' ∧ x false = y ∧ EtaleSolution I ζ x (fun i => y' i) ∧
    y' I.z ≠ 0 ∧ finrank ℚ k' ≤ B * finrank ℚ k ∧ ht y' ≤ B * (η + 1) ∧ ∀ P', B ≤ P' → Is I P' y' ∧ ArithmeticMatrix.R.padic_coordinate_condition I ζ m₀ c P' x y' s
variable {C ζ m₀ m c}
theorem SubspaceDivisorData.mono {B B' c' : ℕ} {η : ℝ} {k y s} (h : SubspaceDivisorData C ζ m₀ m c B η k y s) (eta_pos : 0 ≤ η) (e : B ≤ B') (f : c ≤ c') :
    SubspaceDivisorData C ζ m₀ m c' B' η k y s := by
  obtain ⟨I, x, k, _, y', w, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩ := h
  refine ⟨I, x, k, ‹_›, y', w, a1, a2, a3, le_one_sub_inv_mul.trans (Nat.mul_le_mul_right _ e), iterate_two_pow_le_ack.trans (by gcongr),
    fun P p => (iterate_ack_le_higher_ack P (e.trans p)).imp_right fun g => ⟨g.1, fun l Y Λ evr_100 blm_100 def_100 => ?_⟩⟩
  obtain ⟨N, d1, d2, d3⟩ := g.2 l Y Λ evr_100 blm_100 def_100
  exact ⟨N, d1, d2.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right (by omega) f)), d3⟩
theorem finite_feature_height_bound (h0 : is_admissible_matrix.galois_equivariant_correspondence_growth.integral_differential_tensor_lattice) {y} {k : Equ_100} [NumberField k] {ξ} (h : ArithmeticMatrix.equivariant_coordinate_condition_1 C y k ξ) (c₀ c) (σ : ℂ ≃+* ℂ) :
    finite_feature_condition (ht ξ) (σ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c)) := (show (ξ (c, c₀) : ℂ) = exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c from h.2 _) ▸ number_field_extension_of_idempotents h0 ξ _ σ

end finite_scale_index.H.U.AffineLieDomainMap
