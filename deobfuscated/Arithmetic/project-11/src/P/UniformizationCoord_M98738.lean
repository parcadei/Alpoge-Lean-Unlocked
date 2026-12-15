import P.SmoothHomogeneousFamily_M18426
import P.MeasureOrLeAdd_M66921

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds_1.meromorphic_valuation_condition_2

open Ari_102 Ari_102.number_field_zeta_condition MetricCone

section Points

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : IndependentSum W n}
  {κ κ₁ : ℝ} {l : ℝ≥0} {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem uniformization_coord {q : ℕ} [NeZero q] {E : σ → characteristic_locus → ZMod q}
    (h : siegel_uniformization_1 fun ω α => E α ω) (β : σ) : siegel_uniformization_1 (E β) :=
  h.comp (PrimeLocalAnalysis.prime_condition_of_surjective (Pi.evalAddMonoidHom (fun _ : σ => ZMod q) β)
    fun c => ⟨fun _ => c, rfl⟩)

private theorem dist_truncated_residue_sum (hz : IndependentSumAdditivity ζ κ κ₁ l) (E E' : σ → characteristic_locus → ZMod (p ^ n))
    (a : σ × Fin n → ℝ≥0) (hE : siegel_uniformization_1 fun ω α => E α ω) (hle_121 : siegel_uniformization_1 fun ω α => E' α ω)
    (s : Finset σ) :
    dist (ζ E fun x => if x.1 ∈ s then a x else 0) (ζ E' fun x => if x.1 ∈ s then a x else 0) ≤
      ∑ α ∈ s, 4 * (l * ∑ j, a (α, j)) * √(PrimeLocalAnalysis.H fun ω => E α ω - E' α ω) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, ↓reduceIte, Finset.sum_empty]
    let i : Empty ↪ σ := Function.Embedding.ofIsEmpty
    rw [hz.sub E i _ hE fun _ _ => rfl, hz.sub E' i _ hle_121 fun _ _ => rfl,
      Subsingleton.elim (E ∘ i) (E' ∘ i), dist_self]
  | insert β s hβ ih =>
    let i : Unit ↪ σ := ⟨fun _ => β, fun _ _ _ => rfl⟩
    have hsplit : (fun x : σ × Fin n => if x.1 ∈ insert β s then a x else 0) =
        (fun x => if x.1 = β then a x else 0) + fun x => if x.1 ∈ s then a x else 0 := by
      funext x
      by_cases h : x.1 = β <;> simp [h, hβ]
    have h_loc_6107 : ∀ F : σ → characteristic_locus → ZMod (p ^ n), (siegel_uniformization_1 fun ω α => F α ω) →
        ζ F (fun x => if x.1 = β then a x else 0) = ζ (F ∘ i) fun x => a (β, x.2) := fun F hF => by
      rw [hz.sub F i _ hF fun x hx => ite_eq_right_iff.2 fun h => (hx ⟨(), h.symm⟩).elim]
      congr 1
      funext x
      exact ite_eq_left rfl
    rw [hsplit, hz.add E _ _ hE, hz.add E' _ _ hle_121, Finset.sum_insert hβ, h_loc_6107 E hE,
      h_loc_6107 E' hle_121]
    refine (dist_translate_scaled_sum _ _ _ _).trans (add_le_add ?_ ih)
    exact hz.mod (E β) (E' β) _ (uniformization_coord hE β) (uniformization_coord hle_121 β)

end Points

def prime_measure_estimate_6 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → residue_measure) (P : Nat.Primes) (E E' : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)) (p p' : ℝ)
      (a : σ × Fin n → ℝ≥0),
    P ∈ S.finite_place_sum_bound → modular_event_bound ((P : ℕ) ^ n) Z E p → modular_event_bound ((P : ℕ) ^ n) Z E' p' → p + p' ≤ 1 / 2 →
    dist (S.exists_nonsingular_derivative_matrix P E a) (S.exists_nonsingular_derivative_matrix P E' a) ≤ (∑ x, (a x : ℝ)) * S.scaled_sqrt_binary_entropy_with_log_term (p + p')

theorem prime_measure_condition_22 : prime_measure_estimate_6 := by
  intro A d n S σ _ _ Z P E E' p p' a hP hE hle_121 hpp
  have hp : 0 ≤ p + p' :=
    add_nonneg (MeasureTheory.measureReal_nonneg.trans hE.2)
      (MeasureTheory.measureReal_nonneg.trans hle_121.2)
  have exh_100 : Real.log (((P : ℕ) ^ n : ℕ) : ℝ) ≤ n * S.log_scale := by
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left (S.member_conditions_eq P hP).2 n.cast_nonneg
  have hH (α : σ) : PrimeLocalAnalysis.H (fun ω => E α ω - E' α ω) ≤
      Real.binEntropy (p + p') + (p + p') * (n * S.log_scale) :=
    (finite_residue_measure_bound_3 _ Z E E' p p' hE hle_121 hpp α).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left exh_100 hp))
  have h := dist_truncated_residue_sum (S.local_bound P hP) E E' a hE.1 hle_121.1 Finset.univ
  simp only [Finset.mem_univ, ↓reduceIte] at h
  refine h.trans ?_
  rw [PrimeCutoffData.scaled_sqrt_binary_entropy_with_log_term, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [NNReal.coe_sum, show ∀ x y z : ℝ, 4 * (x * y) * z = y * (4 * x * z) by
    intros; ring]
  gcongr
  exact hH α

def prime_measure_uniformity : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (P : Nat.Primes) (E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)) (a b : σ × Fin n → ℝ≥0),
    P ∈ S.finite_place_sum_bound → siegel_uniformization_1 (fun ω α => E α ω) →
    dist (S.exists_nonsingular_derivative_matrix P E a) (S.exists_nonsingular_derivative_matrix P E b) = prime_cutoff_pairing S a b ∧ isi_100 (S.exists_nonsingular_derivative_matrix P E a) = prime_cutoff_pairing S a 0 ∧
      matrix_family_bilinear_form (S.exists_nonsingular_derivative_matrix P E a) (S.exists_nonsingular_derivative_matrix P E b) = paired_residue_bound S (fun x => (a x : ℝ)) fun x => (b x : ℝ)

section FiniteFamilies_3

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem paired_residue_sub_self (S : PrimeCutoffData d n) (u v : σ × Fin n → ℝ) :
    paired_residue_bound S (fun x => u x - v x) (fun x => u x - v x) =
      paired_residue_bound S u u - paired_residue_bound S u v - paired_residue_bound S v u + paired_residue_bound S v v := by
  simp only [paired_residue_bound, sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring

private theorem paired_residue_le_sum_sq (S : PrimeCutoffData d n) (c : σ × Fin n → ℝ) :
    paired_residue_bound S c c ≤ n * S.κ * ∑ α, (∑ j, |c (α, j)|) ^ 2 := by
  have hκ := S.parameter_nonneg_4
  simp only [paired_residue_bound, sum_100, Fintype.sum_prod_type, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  calc _ ≤ |c (α, j) * ((((min (j : ℕ) k : ℕ) : ℝ) + 1) * S.κ) * c (α, k)| := le_abs_self _
    _ = |c (α, j)| * ((((min (j : ℕ) k : ℕ) : ℝ) + 1) * S.κ) * |c (α, k)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (by positivity) hκ)]
    _ ≤ |c (α, j)| * (n * S.κ) * |c (α, k)| := by
      gcongr
      exact_mod_cast (min_le_left _ _).trans_lt j.isLt
    _ = _ := by ring

end FiniteFamilies_3

theorem prime_measure_uniformity_holds : prime_measure_uniformity := by
  intro A d n S σ _ _ P E a b hP hU
  have hip (u v : σ × Fin n → ℝ≥0) : matrix_family_bilinear_form (S.exists_nonsingular_derivative_matrix P E u) (S.exists_nonsingular_derivative_matrix P E v) =
      paired_residue_bound S (fun x => (u x : ℝ)) fun x => (v x : ℝ) :=
    (S.local_bound P hP).gram E u v hU
  have h_loc_6445 (u : σ × Fin n → ℝ≥0) : isi_100 (S.exists_nonsingular_derivative_matrix P E u) ^ 2 =
      paired_residue_bound S (fun x => (u x : ℝ)) fun x => (u x : ℝ) := by
    rw [← hip, MetricCone.matrix_family_bilinear_form, dist_self]
    ring
  have hdist : dist (S.exists_nonsingular_derivative_matrix P E a) (S.exists_nonsingular_derivative_matrix P E b) ^ 2 =
      paired_residue_bound S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x := by
    rw [paired_residue_sub_self, ← hip, ← hip, ← hip, ← hip, MetricCone.matrix_family_bilinear_form, MetricCone.matrix_family_bilinear_form, MetricCone.matrix_family_bilinear_form, MetricCone.matrix_family_bilinear_form,
      dist_self, dist_self, dist_comm (S.exists_nonsingular_derivative_matrix P E b)]
    ring
  refine ⟨?_, ?_, hip a b⟩
  · rw [prime_cutoff_pairing, ← hdist, Real.sqrt_sq dist_nonneg]
  · simp only [prime_cutoff_pairing, Pi.zero_apply, NNReal.coe_zero, sub_zero]
    rw [← h_loc_6445]
    exact (Real.sqrt_sq dist_nonneg).symm

def prime_measure_growth_condition : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (a b : σ × Fin n → ℝ≥0),
    prime_cutoff_pairing S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2

theorem prime_measure_coordinate_bound : prime_measure_growth_condition := by
  intro A d n S σ _ _ a b
  have := S.parameter_nonneg_4
  rw [prime_cutoff_pairing, Real.sq_sqrt']
  exact max_le (paired_residue_le_sum_sq S _) (by positivity)

def prime_cutoff_compatibility_pair : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (a : σ × Fin n → ℝ≥0), prime_cutoff_compatible S (fun P E => S.exists_nonsingular_derivative_matrix P E a) ∧
      prime_cutoff_compatible S fun P E => S.weight_eq P E a

theorem finite_prime_measure_estimate : prime_cutoff_compatibility_pair := by
  intro A d n S σ _ _ a
  refine ⟨fun P hP E g hU => (S.local_bound P hP).modular_action_equivariance E a g hU, fun P hP E g hU => ?_⟩
  obtain ⟨_, _, hz⟩ := (S.isExact P hP).zeta
  exact hz.modular_action_equivariance E a g hU

end ExplicitBounds_1.meromorphic_valuation_condition_2
