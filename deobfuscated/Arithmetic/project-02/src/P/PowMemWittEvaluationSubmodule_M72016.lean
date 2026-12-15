import P.ModelLiftingPrinciples_M58238

noncomputable section

namespace w_arith.SmoothCurve_1.witt_homogeneous_certificate



namespace finite_type_result

variable {L : Type} [Field L] {β : ℕ+ → Set L}

theorem boundary_potential_mono_of_dvd (hβ : InvariantBoundaryPotential β) {x : L} {A B : ℕ+} (hx : x ∈ β A) (h : A ∣ B) :
    x ∈ β B := by
  obtain ⟨c, rfl⟩ := h
  exact hβ.mono A c hx

theorem zero_bounded_and_mem_polar (hβ : InvariantBoundaryPotential β) : (0 : L) ∈ β 1 := by
  rcases hβ.total 0 with h | h
  · exact h
  · simpa using h

theorem exists_unit_scalar_local_factorization (hβ : InvariantBoundaryPotential β) : (1 : L) ∈ β 1 := by
  rcases hβ.total 1 with h | h
  · exact h
  · simpa using h

theorem sum_mem_pow_bound (hβ : InvariantBoundaryPotential β) {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → L)
    (K : ℕ+) (hf : ∀ i ∈ s, f i ∈ β K) : ∑ i ∈ s, f i ∈ β ((2 * K) ^ s.card) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero_bounded_and_mem_polar hβ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact hβ.add K _ (f a) (hf a (Finset.mem_insert_self a s)) (∑ i ∈ s, f i)
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem pow_mem_witt_evaluation_submodule (hβ : InvariantBoundaryPotential β) {x : L} {K : ℕ+} (hx : x ∈ β K) :
    ∀ m : ℕ, x ^ m ∈ β (K ^ m)
  | 0 => by simpa using exists_unit_scalar_local_factorization hβ
  | m + 1 => by
    rw [pow_succ, pow_succ]
    exact hβ.mul _ _ _ (pow_mem_witt_evaluation_submodule hβ hx m) _ hx

theorem exists_nonzero_weighted_fiber (hβ : InvariantBoundaryPotential β) {ι : Type*} [DecidableEq ι] (e : ι → L) (s : Finset ι)
    (hs : s.Nonempty) (h0 : ∀ i ∈ s, e i ≠ 0) :
    ∃ l ∈ s, ∀ l' ∈ s, e l' / e l ∈ β 1 := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    have h_loc_7203 : e a ≠ 0 := h0 a (Finset.mem_insert_self a s)
    rcases s.eq_empty_or_nonempty with rfl | eva_108
    · refine ⟨a, Finset.mem_insert_self a _, fun l' hl' => ?_⟩
      rcases Finset.mem_insert.1 hl' with rfl | h
      · rw [div_self h_loc_7203]; exact exists_unit_scalar_local_factorization hβ
      · simp at h
    · obtain ⟨l, hl, hmax⟩ := ih eva_108 (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      have h_le_2620 : e l ≠ 0 := h0 l (Finset.mem_insert_of_mem hl)
      rcases hβ.total (e a / e l) with h | h
      · refine ⟨l, Finset.mem_insert_of_mem hl, fun l' hl' => ?_⟩
        rcases Finset.mem_insert.1 hl' with rfl | h'
        · exact h
        · exact hmax l' h'
      · rw [inv_div] at h
        refine ⟨a, Finset.mem_insert_self a s, fun l' hl' => ?_⟩
        rcases Finset.mem_insert.1 hl' with rfl | h'
        · rw [div_self h_loc_7203]; exact exists_unit_scalar_local_factorization hβ
        · have hm := hβ.mul 1 1 _ (hmax l' h') _ h
          rw [mul_one] at hm
          have hq : e l' / e l * (e l / e a) = e l' / e a := by
            field_simp
          rwa [hq] at hm

end finite_type_result

theorem finite_type_result : reduction_condition_8 := by
  intro _ n m N
  refine ⟨(2 * (N * N)) ^ n * ((2 * (N * 1)) ^ n) ^ m, ?_⟩
  intro L _ β e hβ
  classical
  constructor
  · intro γ hγ
    have h := finite_type_result.sum_mem_pow_bound hβ Finset.univ (fun l => γ l * e l) (N * N)
      (fun l _ => hβ.mul _ _ _ (hγ l).1 _ (hγ l).2)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact finite_type_result.boundary_potential_mono_of_dvd hβ h (dvd_mul_of_dvd_right (dvd_mul_right _ _) N)
  · intro he
    have eva_108 : (Finset.univ.filter fun l => e l ≠ 0).Nonempty := by
      obtain ⟨l, hl⟩ := Function.ne_iff.1 he
      exact ⟨l, by simpa using hl⟩
    obtain ⟨l, hl, hmax⟩ := finite_type_result.exists_nonzero_weighted_fiber hβ e _ eva_108
      (fun i hi => (Finset.mem_filter.1 hi).2)
    have h_le_2620 : e l ≠ 0 := (Finset.mem_filter.1 hl).2
    refine ⟨l, h_le_2620, fun γ w hγ hw => ?_⟩
    have hq : ∀ l', e l' / e l ∈ β 1 := by
      intro l'
      by_cases h : e l' = 0
      · rw [h, zero_div]; exact finite_type_result.zero_bounded_and_mem_polar hβ
      · exact hmax l' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    have hs := finite_type_result.sum_mem_pow_bound hβ Finset.univ (fun l' => γ l' * (e l' / e l)) (N * 1)
      (fun l' _ => hβ.mul _ _ _ (hγ l') _ (hq l'))
    rw [Finset.card_univ, Fintype.card_fin] at hs
    have heq : (∑ l', γ l' * e l') / e l = ∑ l', γ l' * (e l' / e l) := by
      rw [Finset.sum_div]
      simp only [mul_div_assoc]
    rw [heq]
    have hw' := hβ.mul _ _ w hw _ (finite_type_result.pow_mem_witt_evaluation_submodule hβ hs m)
    exact finite_type_result.boundary_potential_mono_of_dvd hβ hw' (mul_dvd_mul_left N (dvd_mul_left _ _))

end w_arith.SmoothCurve_1.witt_homogeneous_certificate
