import P.ExistsChartForParameterFiber_M12966
import P.TotalDegreeAevalLeOfWeightedHomogeneou_M79885

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)

namespace is_polynomial_specialization_1

variable {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K] [CommRing S] [Algebra K S] {n : ℕ}
  {w : η → WittVector p S}

theorem witt_evaluation_submodule_mono {r r' : ℝ} (h : r ≤ r') : witt_evaluation_submodule p K n w r ≤ witt_evaluation_submodule p K n w r' :=
  Submodule.map_mono fun _ hQ => mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

theorem one_mem_witt_evaluation_zero : (1 : S) ∈ witt_evaluation_submodule p K n w 0 := by
  have h := pow_mem_weight_filtration_4 (Submodule.zero_mem (weight_filtration_1 p (fun _ : η => n) K 1 0)) 0
  rw [pow_zero, Nat.cast_zero, zero_mul] at h
  exact ⟨1, h, map_one (ev K _ w)⟩

theorem mul_mem_witt_evaluation_submodule {r r' : ℝ} {y z : S} (hy : y ∈ witt_evaluation_submodule p K n w r) (hz : z ∈ witt_evaluation_submodule p K n w r') :
    y * z ∈ witt_evaluation_submodule p K n w (r + r') := by
  obtain ⟨Q, hQ, rfl⟩ := hy
  obtain ⟨R, hR, rfl⟩ := hz
  exact ⟨Q * R, mul_mem_weight_filtration_add_2 hQ hR, map_mul (ev K _ w) Q R⟩

variable (p K n w)

def bounded_polynomial_submodule (σ : Type) (r : ℝ) : Submodule K (MvPolynomial σ S) where
  carrier := {g | ∀ I, g.coeff I ∈ witt_evaluation_submodule p K n w r}
  add_mem' := fun hg hh I => by
    simpa [AddMonoidAlgebra.coeff_add] using Submodule.add_mem _ (hg I) (hh I)
  zero_mem' := fun I => by simp [AddMonoidAlgebra.coeff_zero]
  smul_mem' := fun a g hg I => by rw [coeff_smul]; exact Submodule.smul_mem _ a (hg I)

variable {p K n w} {σ : Type}

theorem bounded_polynomial_submodule_mono {r r' : ℝ} (h : r ≤ r') : bounded_polynomial_submodule p K n w σ r ≤ bounded_polynomial_submodule p K n w σ r' :=
  fun _ hg I => witt_evaluation_submodule_mono h (hg I)

theorem one_mem_bounded_polynomial_submodule_1 : (1 : MvPolynomial σ S) ∈ bounded_polynomial_submodule p K n w σ 0 := fun I => by
  classical
  rw [coeff_one]
  split_ifs
  · exact one_mem_witt_evaluation_zero
  · exact Submodule.zero_mem _

omit [Fact p.Prime] in
theorem mem_bounded_polynomial_submodule {r : ℝ} {s : S} (hs : s ∈ witt_evaluation_submodule p K n w r) : (C s : MvPolynomial σ S) ∈ bounded_polynomial_submodule p K n w σ r :=
  fun I => by
    classical
    rw [coeff_C]
    split_ifs
    · exact hs
    · exact Submodule.zero_mem _

theorem mem_bounded_polynomial_degree_zero (v : σ) : (X v : MvPolynomial σ S) ∈ bounded_polynomial_submodule p K n w σ 0 := fun I => by
  classical
  rw [coeff_X]
  split_ifs
  · exact one_mem_witt_evaluation_zero
  · exact Submodule.zero_mem _

theorem mul_mem_bounded_polynomial_submodule_1 {r r' : ℝ} {g h : MvPolynomial σ S} (hg : g ∈ bounded_polynomial_submodule p K n w σ r)
    (hh : h ∈ bounded_polynomial_submodule p K n w σ r') : g * h ∈ bounded_polynomial_submodule p K n w σ (r + r') := fun I => by
  classical
  rw [coeff_mul]
  exact Submodule.sum_mem _ fun x _ => mul_mem_witt_evaluation_submodule (hg x.1) (hh x.2)

theorem pow_mem_bounded_polynomial_submodule {r : ℝ} {g : MvPolynomial σ S} (hg : g ∈ bounded_polynomial_submodule p K n w σ r) (k : ℕ) :
    g ^ k ∈ bounded_polynomial_submodule p K n w σ (k * r) := by
  induction k with
  | zero => simpa using one_mem_bounded_polynomial_submodule_1
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_bounded_polynomial_submodule_1 ih hg

theorem prod_mem_bounded_polynomial_submodule {ι : Type} (s : Finset ι) (g : ι → MvPolynomial σ S) (r : ι → ℝ)
    (hg : ∀ i ∈ s, g i ∈ bounded_polynomial_submodule p K n w σ (r i)) : ∏ i ∈ s, g i ∈ bounded_polynomial_submodule p K n w σ (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_bounded_polynomial_submodule_1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_bounded_polynomial_submodule_1 (hg i (Finset.mem_insert_self i s))
      (ih fun i' hi' => hg i' (Finset.mem_insert_of_mem hi'))

theorem aeval_mem_bounded_polynomial_submodule {τ : Type} (F : MvPolynomial τ ℤ) (f : τ → MvPolynomial σ S) (wt : τ → ℕ) {D : ℕ}
    (t : ℝ) (hF : IsWeightedHomogeneous wt F D) (hf : ∀ v ∈ F.vars, f v ∈ bounded_polynomial_submodule p K n w σ (wt v * t)) :
    aeval f F ∈ bounded_polynomial_submodule p K n w σ (D * t) := by
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [eq_intCast, ← zsmul_eq_mul]
  refine zsmul_mem ?_ _
  have height_bound_prod := prod_mem_bounded_polynomial_submodule a.support (fun i => f i ^ a i) (fun i => a i * (wt i * t))
    fun i hi => pow_mem_bounded_polynomial_submodule (hf i ((mem_vars_iff_mem_support i).2 ⟨a, ha, hi⟩)) (a i)
  refine bounded_polynomial_submodule_mono (le_of_eq ?_) height_bound_prod
  rw [← hF (mem_support_iff.mp ha), Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_eq_mul, Nat.cast_mul]
  ring

variable (p K n w σ)

def FiltrationBreakpoints (N c : ℕ) (t : ℝ) (A : WittVector p (MvPolynomial σ S)) : Prop :=
  ∀ j < N, A.coeff j ∈ bounded_polynomial_submodule p K n w σ ((c * p ^ j : ℕ) * t)

variable {p K n w σ}

theorem FiltrationBreakpoints.add {N c : ℕ} {t : ℝ} {A B : WittVector p (MvPolynomial σ S)} (hA : FiltrationBreakpoints p K n w σ N c t A)
    (hB : FiltrationBreakpoints p K n w σ N c t B) : FiltrationBreakpoints p K n w σ N c t (A + B) := fun j hj => by
  rw [WittVector.add_coeff]
  refine aeval_mem_bounded_polynomial_submodule _ _ _ t (w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1.Loc.witt_add_weighted_homogeneous p c j) ?_
  rintro ⟨b, i⟩ wed_100
  have hi : i < N := lt_of_lt_of_le (Finset.mem_range.1 (Finset.mem_product.1 (WittVector.wittAdd_vars p j wed_100)).2)
    (Nat.succ_le_of_lt hj)
  fin_cases b
  · simpa [w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1.Loc.pair_weight] using hA i hi
  · simpa [w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1.Loc.pair_weight] using hB i hi

theorem FiltrationBreakpoints.mul {N c : ℕ} {t : ℝ} {A B : WittVector p (MvPolynomial σ S)} (hA : FiltrationBreakpoints p K n w σ N c t A)
    (hB : FiltrationBreakpoints p K n w σ N 0 t B) : FiltrationBreakpoints p K n w σ N c t (A * B) := fun j hj => by
  rw [WittVector.mul_coeff]
  have h := w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1.Loc.witt_mul_weighted_homogeneous p c 0 j
  rw [add_zero] at h
  refine aeval_mem_bounded_polynomial_submodule _ _ _ t h ?_
  rintro ⟨b, i⟩ wed_100
  have hi : i < N := lt_of_lt_of_le (Finset.mem_range.1 (Finset.mem_product.1 (WittVector.wittMul_vars p j wed_100)).2)
    (Nat.succ_le_of_lt hj)
  fin_cases b
  · simpa [w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1.Loc.pair_weight] using hA i hi
  · simpa [w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1.Loc.pair_weight] using hB i hi

theorem FiltrationBreakpoints.pol_100 {N c : ℕ} {t : ℝ} {ι : Type} (s : Finset ι) (A : ι → WittVector p (MvPolynomial σ S))
    (hA : ∀ i ∈ s, FiltrationBreakpoints p K n w σ N c t (A i)) : FiltrationBreakpoints p K n w σ N c t (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro j _
    rw [Finset.sum_empty, WittVector.zero_coeff]
    exact Submodule.zero_mem _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hA i (Finset.mem_insert_self i s)).add (ih fun i' hi' => hA i' (Finset.mem_insert_of_mem hi'))

end is_polynomial_specialization_1

open is_polynomial_specialization_1 in
theorem coeff_map_add_smul_mem_witt_eval_submodule : is_polynomial_specialization_1 := by
  intro p _ m c d K S ι κ η _ _ _ _ _ x ν w Q I hQ hx hν
  classical
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = p / p ^ (m + 1) := ⟨_, rfl⟩
  have is_unit_of_matrix_base_change : ∀ (a : WittVector p S) (c' : ℕ), bounded_adjoin_representation p K (m + 1) w c' a →
      FiltrationBreakpoints p K (m + 1) w (RelationTerm fun _ : κ => m + 1) (m + 1) c' t (WittVector.map C a) := by
    intro a c' ha j hj
    have e : ((c' * p ^ j : ℕ) : ℝ) * t = c' * p ^ (j + 1) / p ^ (m + 1) := by
      rw [ht]; push_cast; ring
    rw [WittVector.map_coeff, e]
    exact mem_bounded_polynomial_submodule (ha j hj)
  have huni : ∀ k, FiltrationBreakpoints p K (m + 1) w (RelationTerm fun _ : κ => m + 1) (m + 1) 0 t (exists_universal_support_polynomial p (fun _ : κ => m + 1) S k) := by
    intro k j hj
    simp only [exists_universal_support_polynomial, WittVector.coeff_mk, hj, ↓reduceDIte]
    simpa using mem_bounded_polynomial_degree_zero (p := p) (K := K) (n := m + 1) (w := w) _
  have hX : ∀ l, FiltrationBreakpoints p K (m + 1) w (RelationTerm fun _ : κ => m + 1) (m + 1) c t
      (WittVector.map C (x l) + ∑ k, WittVector.map C (ν l k) * exists_universal_support_polynomial p (fun _ : κ => m + 1) S k) := fun l =>
    (is_unit_of_matrix_base_change _ _ (hx l)).add (FiltrationBreakpoints.pol_100 _ _ fun k _ => (is_unit_of_matrix_base_change _ _ (hν l k)).mul (huni k))
  suffices h : map_of_equiv_add_smul p m x ν Q ∈ bounded_polynomial_submodule p K (m + 1) w (RelationTerm fun _ : κ => m + 1) ((c * d : ℕ) : ℝ) from h I
  unfold map_of_equiv_add_smul ev
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have height_bound_prod := prod_mem_bounded_polynomial_submodule a.support _ (fun v => a v * ((c * p ^ v.1.2 : ℕ) * t))
    fun v _ => pow_mem_bounded_polynomial_submodule (hX v.1.1 v.1.2 v.2) (a v)
  refine bounded_polynomial_submodule_mono ?_ height_bound_prod
  have exists_weighted_homogeneous_monic_relation := mem_iff_support_weight_le.1 hQ a ha
  calc ∑ v ∈ a.support, (a v : ℝ) * ((c * p ^ v.1.2 : ℕ) * t) = c * finrank_adjoin_le_card_of_galois_labels p 1 a := by
        rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [ht]
        simp only [exists_monic_division_degree_bound, Pi.one_apply, Nat.cast_mul, Nat.cast_pow]
        ring
    _ ≤ c * d := mul_le_mul_of_nonneg_left exists_weighted_homogeneous_monic_relation (Nat.cast_nonneg c)
    _ = ((c * d : ℕ) : ℝ) := by push_cast; ring

end w_arith.FixedDegree_1
