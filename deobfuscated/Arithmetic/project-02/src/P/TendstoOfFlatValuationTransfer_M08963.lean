import P.Full_M70473

noncomputable section

namespace w_arith.ValuativeSubspaces.dedekind_arithmetic_condition

open IntermediateFieldIndependence_2 IntermediateField Module Set
open scoped NNReal

section
variable {ι M : Type}

theorem one_le_prod_max_abs_1 (u : ι → ℝ≥0) (s : Finset ι) : 1 ≤ size u s := le_sup_left

theorem one_add_sum_pos_and_ge (u : ι → ℝ≥0) {s : Finset ι} {i : ι} (h : i ∈ s) : u i ≤ size u s :=
  (Finset.le_sup h).trans le_sup_right

theorem auxiliary_index_card_le {u : ι → ℝ≥0} {s : Finset ι} {c : ℝ≥0} : size u s ≤ c ↔ 1 ≤ c ∧ ∀ i ∈ s, u i ≤ c := by
  simp [size]

theorem size_pos_1 (u : ι → ℝ≥0) (s : Finset ι) : 0 < (size u s : ℝ) :=
  NNReal.coe_pos.2 (one_pos.trans_le (one_le_prod_max_abs_1 u s))

variable [Field M]

theorem exp_log_size (a : ι → M) (s : Finset ι) (v : Valuation M ℝ≥0) :
    Real.exp (is_algebraic_of_mem_adjoin_1 a s v) = size (fun i => v (a i)) s := Real.exp_log (size_pos_1 _ _)

theorem matrix_intertwining_size_nonneg (a : ι → M) (s : Finset ι) : 0 ≤ is_algebraic_of_mem_adjoin_1 a s := fun _ =>
  Real.log_nonneg (by exact_mod_cast one_le_prod_max_abs_1 _ _)

end

section
variable {F M : Type} [Field F] [Field M] [Algebra F M] {φ ψ : Valuation M ℝ≥0 → ℝ} {f g : M}

theorem real_valuation_condition_2.finite_place_le_one_of_mem {v : Valuation M ℝ≥0} (h : real_valuation_condition_2 F v) (c : F) : v (algebraMap F M c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (h c hc).le

theorem EquivariantPeriodMap.mono (h : φ ≤ ψ) : EquivariantPeriodMap F φ ⊆ EquivariantPeriodMap F ψ := fun _ hf v wed_100 => (hf v wed_100).trans (Real.exp_le_exp.2 (h v))

theorem EquivariantPeriodMap.mul (hf : f ∈ EquivariantPeriodMap F φ) (hg : g ∈ EquivariantPeriodMap F ψ) : f * g ∈ EquivariantPeriodMap F (φ + ψ) := fun v wed_100 => by
  rw [map_mul, NNReal.coe_mul, Pi.add_apply, Real.exp_add]
  exact mul_le_mul (hf v wed_100) (hg v wed_100) (by positivity) (by positivity)

theorem EquivariantPeriodMap.const (c : F) : algebraMap F M c ∈ EquivariantPeriodMap F (0 : Valuation M ℝ≥0 → ℝ) := fun v wed_100 => by
  simpa using wed_100.finite_place_le_one_of_mem c

theorem EquivariantPeriodMap.tendsto_of_flat_valuation_transfer : (1 : M) ∈ EquivariantPeriodMap F (0 : Valuation M ℝ≥0 → ℝ) := by simpa using EquivariantPeriodMap.const (M := M) (1 : F)

theorem EquivariantPeriodMap.pow (hf : f ∈ EquivariantPeriodMap F φ) (n : ℕ) : f ^ n ∈ EquivariantPeriodMap F (n • φ) := by
  induction n with
  | zero => simpa using EquivariantPeriodMap.tendsto_of_flat_valuation_transfer
  | succ n ih => rw [pow_succ, succ_nsmul]; exact EquivariantPeriodMap.mul ih hf

theorem EquivariantPeriodMap.witt_filtration_finset_prod {ι : Type} (s : Finset ι) {f : ι → M} {φ : ι → Valuation M ℝ≥0 → ℝ} (h : ∀ i ∈ s, f i ∈ EquivariantPeriodMap F (φ i)) :
    ∏ i ∈ s, f i ∈ EquivariantPeriodMap F (∑ i ∈ s, φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using EquivariantPeriodMap.tendsto_of_flat_valuation_transfer
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact EquivariantPeriodMap.mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem EquivariantPeriodMap.is_algebraic_of_mem_adjoin_1 {ι : Type} (a : ι → M) {s : Finset ι} {i : ι} (h : i ∈ s) : a i ∈ EquivariantPeriodMap F (is_algebraic_of_mem_adjoin_1 a s) := fun v _ => by
  rw [exp_log_size]; exact_mod_cast one_add_sum_pos_and_ge (fun i => v (a i)) h

variable (F φ) in
def effective_form_submodule : Submodule F M where
  carrier := EquivariantPeriodMap F φ
  zero_mem' v _ := by simpa using (Real.exp_pos _).le
  add_mem' {a b} ha hb v wed_100 := by
    refine le_trans (NNReal.coe_le_coe.2 (v.map_add a b)) ?_
    rw [NNReal.coe_max]; exact max_le (ha v wed_100) (hb v wed_100)
  smul_mem' c a ha := by
    rw [Algebra.smul_def]; simpa using EquivariantPeriodMap.mul (EquivariantPeriodMap.const c) ha

theorem EquivariantPeriodMap.is_unit_of_specialized_block_matrix {S : Set M} (h : S ⊆ EquivariantPeriodMap F φ) (hf : f ∈ Submodule.span F S) : f ∈ EquivariantPeriodMap F φ :=
  Submodule.span_le (p := effective_form_submodule F φ) |>.2 h hf

theorem EquivariantPeriodMap.mem_period_sub_iff {ι : Type} (a : ι → M) (s : Finset ι) :
    f ∈ EquivariantPeriodMap F (φ - dedekind_arithmetic_condition.is_algebraic_of_mem_adjoin_1 a s) ↔ f ∈ EquivariantPeriodMap F φ ∧ ∀ i ∈ s, f * a i ∈ EquivariantPeriodMap F φ := by
  refine ⟨fun h => ⟨EquivariantPeriodMap.mono (sub_le_self _ (matrix_intertwining_size_nonneg a s)) h, fun i hi => ?_⟩, fun h v wed_100 => ?_⟩
  · simpa using EquivariantPeriodMap.mul h (EquivariantPeriodMap.is_algebraic_of_mem_adjoin_1 a hi)
  · rw [Pi.sub_apply, Real.exp_sub, exp_log_size, le_div_iff₀ (size_pos_1 _ _)]
    have : v f * size (fun i => v (a i)) s ≤ NNReal.mk (Real.exp (φ v)) (Real.exp_pos _).le := by
      rw [size, NNReal.mul_sup, NNReal.mul_finset_sup, mul_one, sup_le_iff, Finset.sup_le_iff]
      exact ⟨h.1 v wed_100, fun i hi => by rw [← map_mul]; exact h.2 i hi v wed_100⟩
    exact_mod_cast this

theorem EffectiveForm_1.mem_effective_form_of_nonneg (h : 0 ≤ φ) : φ ∈ EffectiveForm_1 F := ⟨1, one_ne_zero, EquivariantPeriodMap.mono h EquivariantPeriodMap.tendsto_of_flat_valuation_transfer⟩

theorem EffectiveForm_1.add (h : φ ∈ EffectiveForm_1 F) (h' : ψ ∈ EffectiveForm_1 F) : φ + ψ ∈ EffectiveForm_1 F :=
  let ⟨f, pair_eq_code_of_equality, hf⟩ := h
  let ⟨g, symmetric_shear_conjugation, hg⟩ := h'
  ⟨f * g, mul_ne_zero pair_eq_code_of_equality symmetric_shear_conjugation, EquivariantPeriodMap.mul hf hg⟩

theorem EffectiveForm_1.local_data_add_nsmul (h : φ ∈ EffectiveForm_1 F) (n : ℕ) : n • φ ∈ EffectiveForm_1 F :=
  let ⟨f, pair_eq_code_of_equality, hf⟩ := h
  ⟨f ^ n, pow_ne_zero n pair_eq_code_of_equality, EquivariantPeriodMap.pow hf n⟩

theorem projective_measure_condition.mono {A B : Finset M} (h : projective_measure_condition F A) (hAB : A ⊆ B) : projective_measure_condition F B :=
  ⟨fun z => (h.1 z).tower_top_of_subalgebra_le (A := (adjoin F (A : Set M)).toSubalgebra)
    (B := (adjoin F (B : Set M)).toSubalgebra) (adjoin.mono F _ _ hAB)⟩

variable {S T : Set M} {d e : ℕ}

theorem BaseChangeCompatibility.exists_bounded_local_ideal_expansion : BaseChangeCompatibility F S 0 := ⟨Fin.elim0, fun i => i.elim0, linearIndependent_empty_type⟩

theorem BaseChangeCompatibility.mono (h : BaseChangeCompatibility F S d) (hS : S ⊆ T) : BaseChangeCompatibility F T d :=
  let ⟨f, hf, hl⟩ := h
  ⟨f, fun i => hS (hf i), hl⟩

theorem BaseChangeCompatibility.base_change_of_linear_independent {ι : Type} [Fintype ι] (f : ι → M) (hf : ∀ i, f i ∈ S) (hl : LinearIndependent F f)
    (h : d ≤ Fintype.card ι) : BaseChangeCompatibility F S d :=
  ⟨fun i => f ((Fintype.equivFin ι).symm (i.castLE h)), fun _ => hf _,
    hl.comp _ ((Fintype.equivFin ι).symm.injective.comp (Fin.castLE_injective h))⟩

theorem ring_prime_ideal_condition.mono (h : ring_prime_ideal_condition F T d) (hS : S ⊆ T) (hd : d ≤ e) : ring_prime_ideal_condition F S e := fun n hn => (h n (hn.mono hS)).trans hd

theorem ring_prime_ideal_condition.exists_point_of_homogeneous_zero (h : ring_prime_ideal_condition F S d) : ∃ e, BaseChangeCompatibility F S e ∧ ring_prime_ideal_condition F S e := by
  classical
  exact ⟨Nat.findGreatest (BaseChangeCompatibility F S) d, Nat.findGreatest_spec d.zero_le BaseChangeCompatibility.exists_bounded_local_ideal_expansion,
    fun n hn => Nat.le_findGreatest (h n hn) hn⟩

theorem ring_prime_ideal_condition.linear_combination_of_unit_det (h : ring_prime_ideal_condition F S d) : ∃ (e : ℕ) (g : Fin e → M), e ≤ d ∧ (∀ i, g i ∈ S) ∧
    LinearIndependent F g ∧ S ⊆ Submodule.span F (range g) := by
  obtain ⟨e, ⟨g, hg, hl⟩, he⟩ := h.exists_point_of_homogeneous_zero
  refine ⟨e, g, h e ⟨g, hg, hl⟩, hg, hl, fun z hz => by_contra fun hn => ?_⟩
  exact absurd (he (e + 1) ⟨Fin.cons z g, Fin.cases hz hg, hl.finCons hn⟩) (by omega)

end

section
variable {G : Type} [AddCommGroup G] {C valuation_subring_tuple_condition : Set G} {A : G}

theorem AnalyticFamilyOnDomain.nsmul_mem_of_mem_kernel (h : AnalyticFamilyOnDomain C valuation_subring_tuple_condition) (hA : A ∈ C) {n : ℕ} (hn : 0 < n) : n • A ∈ C := by
  induction n, hn using Nat.le_induction with
  | base => simpa using hA
  | succ n _ ih => rw [succ_nsmul]; exact h.add_residue_representatives _ ih _ hA

theorem AnalyticFamilyOnDomain.valuation_tuple_nsmul (h : AnalyticFamilyOnDomain C valuation_subring_tuple_condition) (hA : A ∈ valuation_subring_tuple_condition) (n : ℕ) : n • A ∈ valuation_subring_tuple_condition := by
  induction n with
  | zero => simpa using h.zero
  | succ n ih => rw [succ_nsmul]; exact h.add_mem_1 _ ih _ hA

end

end w_arith.ValuativeSubspaces.dedekind_arithmetic_condition
