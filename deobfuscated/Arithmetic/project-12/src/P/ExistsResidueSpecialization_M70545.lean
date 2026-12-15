module

public import P.ExistsUniformTraceBound_M64137
import P.UniformCriterionIffCongruent_M12953
import P.DifferentialMembershipIff_M71497
import P.ExistsNearbyValueWithBoundedFinset_M61581
import P.IntegralStepFunctionOnRay_M63681

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations

abbrev HomogeneousAdditionLaw (I : Finset indexed_three_by_three_matrix) : Type := (n : I) → Fin (SizedAtLeastTwo.size (n : indexed_three_by_three_matrix))

def CMFieldProperties_1 (I : Finset indexed_three_by_three_matrix) (j : ℕ) : Type :=
  {ω : Fin (2 ^ j) → HomogeneousAdditionLaw I // ∀ a, #{i | ω i = a} * Fintype.card (HomogeneousAdditionLaw I) = 2 ^ j}

instance (I : Finset indexed_three_by_three_matrix) (j : ℕ) : Fintype (CMFieldProperties_1 I j) := inferInstanceAs (Fintype {_ω // _})
instance (I : Finset indexed_three_by_three_matrix) (j : ℕ) : DecidableEq (CMFieldProperties_1 I j) := inferInstanceAs (DecidableEq {_ω // _})

abbrev AdmissibleSequenceBounds (I : Finset indexed_three_by_three_matrix) (j : ℕ) : Type := Fin (2 ^ j) → Finset (HomogeneousAdditionLaw I)

variable {I J : Finset indexed_three_by_three_matrix} {j : ℕ}

open Classical in
def exists_multiple_of_eigenvalue_mem (Y : RelationTerm indexed_three_by_three_matrix) (a : HomogeneousAdditionLaw I) : Finset (HomogeneousAdditionLaw I) := univ.filter fun b => Y (exists_countable_compatible_extension I a) (exists_countable_compatible_extension I b)

def CMFieldProperties_1.scaled_pair_sum (Y : RelationTerm indexed_three_by_three_matrix) (ω : CMFieldProperties_1 I j) : AdmissibleSequenceBounds I j := fun i => exists_multiple_of_eigenvalue_mem Y (ω.1 i)

def relation_term_bound (Y : RelationTerm indexed_three_by_three_matrix) (I : Finset indexed_three_by_three_matrix) (j : ℕ) : ℝ :=
  Real.log #(univ.image (CMFieldProperties_1.scaled_pair_sum Y : CMFieldProperties_1 I j → AdmissibleSequenceBounds I j))

def CompatibleLieEmbedding (I : Finset indexed_three_by_three_matrix) (j : ℕ) : ℝ := Real.log (Fintype.card (CMFieldProperties_1 I j))

def det_scaled_evaluations_eq_smul (j : ℕ) : ℝ := √(2 / 2 ^ j)

def configuration_statistic (x : configuration_space indexed_three_by_three_matrix) (I : Finset indexed_three_by_three_matrix) (j : ℕ) : ℝ := det_scaled_evaluations_eq_smul j / 2 * ∫ t in Set.Ioi (0 : ℝ), relation_term_bound (x t) I j

def configuration_level_condition (x : configuration_space indexed_three_by_three_matrix) (E : Finset ℝ) : Prop :=
  (∀ e ∈ E, 0 < e) ∧ ∀ s t, 0 < s → s ≤ t → (∀ e ∈ E, e < s ∨ t ≤ e) → x s = x t

theorem CMFieldProperties_1.smul_mem_of_projector_data (g : Equiv.Perm (Fin (2 ^ j))) (ω : CMFieldProperties_1 I j) (a : HomogeneousAdditionLaw I) :
    #{i | ω.1 (g⁻¹ i) = a} * Fintype.card (HomogeneousAdditionLaw I) = 2 ^ j := FiniteFamilies_8.PeriodKernelBounds.period_kernel_bounds_perm ω.2 g⁻¹ a

instance : MulAction (Equiv.Perm (Fin (2 ^ j))) (CMFieldProperties_1 I j) where
  smul g ω := ⟨fun i => ω.1 (g⁻¹ i), ω.smul_mem_of_projector_data g⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem CMFieldProperties_1.smul_eq_conjugation (g : Equiv.Perm (Fin (2 ^ j))) (ω : CMFieldProperties_1 I j) (i) : (g • ω).1 i = ω.1 (g⁻¹ i) := rfl

theorem CMFieldProperties_1.scaled_pair_sum_smul (Y : RelationTerm indexed_three_by_three_matrix) (g : Equiv.Perm (Fin (2 ^ j))) (ω : CMFieldProperties_1 I j) :
    (g • ω).scaled_pair_sum Y = fun i => ω.scaled_pair_sum Y (g⁻¹ i) := rfl

theorem CMFieldProperties_1.integral_coeff_eval_bound (h : I ⊆ J) (ω : CMFieldProperties_1 J j) (a : HomogeneousAdditionLaw I) :
    #{i | (fun n : I => ω.1 i ⟨n, h n.2⟩) = a} * Fintype.card (HomogeneousAdditionLaw I) = 2 ^ j :=
  FiniteFamilies_8.PeriodKernelBounds.map ω.2 (FiniteFamilies_8.period_kernel_bounds_restrict h fun n : indexed_three_by_three_matrix => Fin (SizedAtLeastTwo.size n)) a

def CMFieldProperties_1.exists_residue_specialization (h : I ⊆ J) (ω : CMFieldProperties_1 J j) : CMFieldProperties_1 I j := ⟨fun i n => ω.1 i ⟨n, h n.2⟩, ω.integral_coeff_eval_bound h⟩

private theorem card_coordinate_extension_1 : Fintype.card (HomogeneousAdditionLaw I) = 2 ^ #I := by
  rw [Fintype.card_pi, ← Fintype.card_coe, ← card_univ, ← prod_const]
  exact prod_congr rfl fun _ _ => Fintype.card_fin 2

private theorem card_pow_eq_mul_card_addition_law (h : #I ≤ j) : Fintype.card (Fin (2 ^ j)) = 2 ^ (j - #I) * Fintype.card (HomogeneousAdditionLaw I) := by
  rw [Fintype.card_fin, card_coordinate_extension_1, ← pow_add, Nat.sub_add_cancel h]

private theorem compatible_extension_apply (a : HomogeneousAdditionLaw I) (n : I) : exists_countable_compatible_extension I a n = a n := dite_eq_left n.2

private theorem compatible_extension_injective : Function.Injective (exists_countable_compatible_extension I : HomogeneousAdditionLaw I → local_residue_space indexed_three_by_three_matrix) := fun a b e =>
  funext fun n => by rw [← compatible_extension_apply a, e, compatible_extension_apply]

private theorem image_eq_iff_sub_mem_low {Y : RelationTerm indexed_three_by_three_matrix} {a b : HomogeneousAdditionLaw I} : exists_multiple_of_eigenvalue_mem Y a = exists_multiple_of_eigenvalue_mem Y b ↔ Y (exists_countable_compatible_extension I a) (exists_countable_compatible_extension I b) := by
  simp only [exists_multiple_of_eigenvalue_mem, Finset.ext_iff, mem_filter, mem_univ, true_and]
  exact ⟨fun h => (h b).2 (Y.refl _), fun h c => ⟨Y.trans (Y.symm h), Y.trans h⟩⟩

private theorem CMFieldProperties_1.scaled_pair_sum_eq_iff {Y : RelationTerm indexed_three_by_three_matrix} {ω ω' : CMFieldProperties_1 I j} :
    ω.scaled_pair_sum Y = ω'.scaled_pair_sum Y ↔ ∀ i, Y (exists_countable_compatible_extension I (ω.1 i)) (exists_countable_compatible_extension I (ω'.1 i)) := by
  simp only [funext_iff, CMFieldProperties_1.scaled_pair_sum, image_eq_iff_sub_mem_low]

theorem CMFieldProperties_1.nonempty_blowup_comparison (h : #I ≤ j) : Nonempty (CMFieldProperties_1 I j) := by
  obtain ⟨ω, hω⟩ := FiniteFamilies_8.exists_period_kernel_of_card_multiple (card_pow_eq_mul_card_addition_law h)
  exact ⟨ω, fun a => (hω a).trans (Fintype.card_fin _)⟩

instance : MulAction.IsPretransitive (Equiv.Perm (Fin (2 ^ j))) (CMFieldProperties_1 I j) where
  exists_smul_eq ω ω' := by
    obtain ⟨σ, hσ⟩ := FiniteFamilies_8.PeriodKernelBounds.exists_perm_of_card_eq ω.2 ω'.2
    exact ⟨σ⁻¹, Subtype.ext (funext hσ)⟩

theorem exists_configuration_levels {x : configuration_space indexed_three_by_three_matrix} (hx : x.EventualResidueModel) : ∃ E, configuration_level_condition x E := by
  obtain ⟨I, hx⟩ := hx
  let b (Y : RelationTerm indexed_three_by_three_matrix) : ℝ := sSup {u | x u = Y}
  refine ⟨(hx.finite.toFinset.image b).filter (0 < ·), fun e he => (mem_filter.1 he).2, fun s t hs hst hE => ?_⟩
  by_contra eva_108
  obtain ⟨ε, hε, hleft⟩ := hx.left t
  have valuation_polynomial_data : t - ε ∈ upperBounds {u | x u = x s} := fun u hu => le_of_not_gt fun hlt => eva_108 <| by
    rcases le_total u t with hut | hut
    · exact hu.symm.trans (hleft u ⟨hlt, hut⟩)
    · exact le_antisymm (hx.mono hst) ((hx.mono hut).trans_eq hu)
  have h₁ : s ≤ b (x s) := le_csSup ⟨_, valuation_polynomial_data⟩ rfl
  have h₂ : b (x s) ≤ t - ε := csSup_le ⟨s, rfl⟩ valuation_polynomial_data
  rcases hE (b (x s)) (mem_filter.2 ⟨mem_image_of_mem _ (by simp), hs.trans_le h₁⟩) with h | h <;> linarith

theorem configuration_level_condition.mono {x : configuration_space indexed_three_by_three_matrix} {E E' : Finset ℝ} (h : configuration_level_condition x E) (hE : E ⊆ E') (h' : ∀ e ∈ E', 0 < e) :
    configuration_level_condition x E' :=
  ⟨h', fun s t hs hst he => h.2 s t hs hst fun e hx => he e (hE hx)⟩

theorem CMFieldProperties_1.scaled_pair_sum_bot : Function.Injective (CMFieldProperties_1.scaled_pair_sum ⊥ : CMFieldProperties_1 I j → AdmissibleSequenceBounds I j) :=
  fun _ _ e => Subtype.ext (funext fun i => compatible_extension_injective (CMFieldProperties_1.scaled_pair_sum_eq_iff.1 e i))

theorem CMFieldProperties_1.scaled_pair_sum_congr {Y Y' : RelationTerm indexed_three_by_three_matrix} (h : Y ≤ Y') {ω ω' : CMFieldProperties_1 I j} (e : ω.scaled_pair_sum Y = ω'.scaled_pair_sum Y) :
    ω.scaled_pair_sum Y' = ω'.scaled_pair_sum Y' :=
  CMFieldProperties_1.scaled_pair_sum_eq_iff.2 fun i => h (CMFieldProperties_1.scaled_pair_sum_eq_iff.1 e i)

theorem CMFieldProperties_1.specialized_pair_sum_congr (h : I ⊆ J) {Y : RelationTerm indexed_three_by_three_matrix} (hY : Y.power_series_evaluation_condition I) (ω ω' : CMFieldProperties_1 J j) :
    ω.scaled_pair_sum Y = ω'.scaled_pair_sum Y ↔ (ω.exists_residue_specialization h).scaled_pair_sum Y = (ω'.exists_residue_specialization h).scaled_pair_sum Y := by
  have hres (η : CMFieldProperties_1 J j) (i) : Y (exists_countable_compatible_extension J (η.1 i)) (exists_countable_compatible_extension I ((η.exists_residue_specialization h).1 i)) :=
    hY (coefficient_order_condition.invariant_pair_approximation_iff.2 fun n hn => (compatible_extension_apply _ ⟨n, h hn⟩).trans (compatible_extension_apply ((η.exists_residue_specialization h).1 i) ⟨n, hn⟩).symm)
  simp only [CMFieldProperties_1.scaled_pair_sum_eq_iff]
  exact forall_congr' fun i => ⟨fun e => Y.trans (Y.symm (hres ω i)) (Y.trans e (hres ω' i)),
    fun e => Y.trans (hres ω i) (Y.trans e (Y.symm (hres ω' i)))⟩

theorem relation_bound_top : relation_term_bound ⊤ I j = 0 := by
  have h : #(univ.image (CMFieldProperties_1.scaled_pair_sum ⊤ : CMFieldProperties_1 I j → AdmissibleSequenceBounds I j)) ≤ 1 := by
    simp only [card_le_one, mem_image]
    rintro _ ⟨ω, -, rfl⟩ _ ⟨ω', -, rfl⟩
    exact CMFieldProperties_1.scaled_pair_sum_eq_iff.2 fun _ => trivial
  rw [relation_term_bound]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h <;> simp [h]

theorem exists_uniform_relation_error (I : Finset indexed_three_by_three_matrix) : ∃ C : ℝ, ∀ (Y : RelationTerm indexed_three_by_three_matrix) (j : ℕ), #I ≤ j →
    |relation_term_bound Y I j - 2 ^ j * exists_uniform_residue_bound I Y| ≤ C * (j + 1) := by
  refine ⟨Fintype.card (HomogeneousAdditionLaw I), fun Y j hj => ?_⟩
  have h := FiniteFamilies_8.log_card_fibers_entropy_bound (by positivity) (card_pow_eq_mul_card_addition_law hj) (exists_multiple_of_eigenvalue_mem Y : HomogeneousAdditionLaw I → Finset (HomogeneousAdditionLaw I))
  have outside_exceptional_primes : (FiniteFamilies_8.differential_membership_iff (Fin (2 ^ j)) (HomogeneousAdditionLaw I) (2 ^ j)).image (exists_multiple_of_eigenvalue_mem Y ∘ ·) =
      univ.image (CMFieldProperties_1.scaled_pair_sum Y : CMFieldProperties_1 I j → AdmissibleSequenceBounds I j) := by
    ext z
    simp only [mem_image, FiniteFamilies_8.mem_words_iff, mem_univ, true_and]
    exact ⟨fun ⟨ω, hω, e⟩ => ⟨⟨ω, hω⟩, e⟩, fun ⟨ω, e⟩ => ⟨ω.1, ω.2, e⟩⟩
  have h_mem_1036 (a : HomogeneousAdditionLaw I) : ({b | exists_multiple_of_eigenvalue_mem Y b = exists_multiple_of_eigenvalue_mem Y a} : Finset (HomogeneousAdditionLaw I)) = exists_multiple_of_eigenvalue_mem Y a := by
    ext b
    rw [mem_filter_univ, eq_comm, image_eq_iff_sub_mem_low]
    simp only [exists_multiple_of_eigenvalue_mem, mem_filter, mem_univ, true_and]
  have exh_100 : Real.log (2 ^ (j - #I) : ℕ) ≤ j := by
    rw [Nat.cast_pow, Real.log_pow]
    have h₂ : Real.log (2 : ℕ) ≤ 1 := (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by norm_num)
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) h₂).trans (Nat.cast_le.2 (Nat.sub_le _ _))
  rw [Fintype.card_fin, outside_exceptional_primes] at h
  simp only [h_mem_1036, Nat.cast_pow (α := ℝ) 2 j, Nat.cast_ofNat] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))

theorem configuration_statistic_eq_half {x : configuration_space indexed_three_by_three_matrix} (hx : x.EventualResidueModel) {n : ℕ} (e : Fin (n + 1) → ℝ) (he : StrictMono e) (h0 : e 0 = 0)
    (hE : configuration_level_condition x (univ.image fun α : Fin n => e α.succ)) (I : Finset indexed_three_by_three_matrix) (j : ℕ) :
    configuration_statistic x I j = det_scaled_evaluations_eq_smul j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * relation_term_bound (x (e α.succ)) I j := by
  obtain ⟨I', hx⟩ := hx
  have hpos (α) : 0 ≤ e α := h0 ▸ he.monotone (Fin.zero_le α)
  have exists_square_parameter_configuration (α : Fin n) (t) (ht : t ∈ Set.Ioc (e α.castSucc) (e α.succ)) : x t = x (e α.succ) := by
    refine hE.2 _ _ ((hpos _).trans_lt ht.1) ht.2 fun _ hβ => ?_
    obtain ⟨β, -, rfl⟩ := mem_image.1 hβ
    rcases lt_or_ge β α with h | h
    · exact .inl ((he.monotone (Fin.succ_le_castSucc_iff.2 h)).trans_lt ht.1)
    · exact .inr (he.monotone (Fin.succ_le_succ_iff.2 h))
  have htop (t) (ht : e (Fin.last n) < t) : x t = ⊤ := by
    obtain ⟨u, hu⟩ := hx.high
    rcases le_total u t with h | h
    · exact top_le_iff.1 (hu.ge.trans (hx.mono h))
    · refine (hE.2 _ _ ((hpos _).trans_lt ht) h fun _ hβ => ?_).trans hu
      obtain ⟨β, -, rfl⟩ := mem_image.1 hβ
      exact .inl ((he.monotone (Fin.le_last _)).trans_lt ht)
  rw [configuration_statistic, ← h0, (FiniteFamilies_8.integral_step_function_on_ray e he.monotone (fun α => relation_term_bound (x (e α.succ)) I j)
    (fun α t ht => by rw [exists_square_parameter_configuration α t ht]) fun t ht => by rw [htop t ht, relation_bound_top]).2]

theorem linear_independent_of_local_matrix (hj : #I ≤ j) {q : ℕ} (Y : Fin (q + 1) → RelationTerm indexed_three_by_three_matrix) (hY : Monotone Y) (h0 : Y 0 ≤ exists_integral_tuple_of_valuation_bound I)
    (hq : Y (Fin.last q) = ⊤) :
    ∃ (n : Fin q → ℕ) (e : CMFieldProperties_1 I j ≃ ∀ i, Fin (n i)),
      (∀ i, Real.log (n i) = relation_term_bound (Y i.castSucc) I j - relation_term_bound (Y i.succ) I j) ∧
      ∀ m ω ω', ω.scaled_pair_sum (Y m) = ω'.scaled_pair_sum (Y m) ↔ ∀ i : Fin q, m ≤ i.castSucc → e ω i = e ω' i := by
  have := CMFieldProperties_1.nonempty_blowup_comparison hj
  have hinv (m) : FiniteFamilies_8.orbit_label_condition (Equiv.Perm (Fin (2 ^ j))) (CMFieldProperties_1.scaled_pair_sum (Y m) : CMFieldProperties_1 I j → AdmissibleSequenceBounds I j) :=
    fun g ω ω' => by
      simp only [CMFieldProperties_1.scaled_pair_sum_eq_iff, CMFieldProperties_1.smul_eq_conjugation]
      exact g⁻¹.forall_congr fun _ => Iff.rfl
  have hinj : Function.Injective (CMFieldProperties_1.scaled_pair_sum (Y 0) : CMFieldProperties_1 I j → AdmissibleSequenceBounds I j) := fun ω ω' e =>
    Subtype.ext <| funext fun i => funext fun n => (compatible_extension_apply _ n).symm.trans <|
      (coefficient_order_condition.invariant_pair_approximation_iff.1 (h0 (CMFieldProperties_1.scaled_pair_sum_eq_iff.1 e i)) n n.2).trans (compatible_extension_apply _ n)
  obtain ⟨n, e, hn, he⟩ := FiniteFamilies_8.linear_independent_of_local_matrix (fun m => (CMFieldProperties_1.scaled_pair_sum (Y m) : CMFieldProperties_1 I j → AdmissibleSequenceBounds I j)) hinv
    (fun i _ _ => CMFieldProperties_1.scaled_pair_sum_congr (hY Fin.castSucc_lt_succ.le)) hinj
    fun _ _ => CMFieldProperties_1.scaled_pair_sum_eq_iff.2 fun _ => by rw [hq]; trivial
  refine ⟨n, e, fun i => ?_, he⟩
  have hpos (m) : #(univ.image (CMFieldProperties_1.scaled_pair_sum (Y m) : CMFieldProperties_1 I j → AdmissibleSequenceBounds I j)) ≠ 0 :=
    card_ne_zero.2 (univ_nonempty.image _)
  have form_nonneg_of_mem : n i ≠ 0 := left_ne_zero_of_mul (hn i ▸ hpos i.castSucc)
  rw [relation_term_bound, relation_term_bound, hn i, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 form_nonneg_of_mem) (Nat.cast_ne_zero.2 (hpos _)),
    add_sub_cancel_right]

private theorem extension_equivariant {g : Equiv.Perm (local_residue_space indexed_three_by_three_matrix)} (hg : Renaming g I) :
    ∃ τ : Equiv.Perm (HomogeneousAdditionLaw I), ∀ a, exists_countable_compatible_extension I (τ a) = g (exists_countable_compatible_extension I a) := by
  let f (a : HomogeneousAdditionLaw I) : HomogeneousAdditionLaw I := fun n => g (exists_countable_compatible_extension I a) n
  have hf (a) : exists_countable_compatible_extension I (f a) = g (exists_countable_compatible_extension I a) := funext fun n => by
    by_cases hn : n ∈ I
    · exact compatible_extension_apply (f a) ⟨n, hn⟩
    · rw [coefficient_order_condition.uniform_criterion_iff_congruent.1 (hg.1 _) n hn, exists_countable_compatible_extension, exists_countable_compatible_extension, dite_eq_right hn, dite_eq_right hn]
  have hinj : Function.Injective f := fun a b e => compatible_extension_injective (g.injective (by rw [← hf, e, hf]))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), hf⟩

theorem scaled_pair_sum_move_iff {g : Equiv.Perm (local_residue_space indexed_three_by_three_matrix)} (hg : Renaming g I) (j : ℕ) :
    ∃ e : CMFieldProperties_1 I j ≃ CMFieldProperties_1 I j, ∀ (Y : RelationTerm indexed_three_by_three_matrix) ω ω',
      (e ω).scaled_pair_sum (Y.move g) = (e ω').scaled_pair_sum (Y.move g) ↔ ω.scaled_pair_sum Y = ω'.scaled_pair_sum Y := by
  obtain ⟨τ, hτ⟩ := extension_equivariant hg
  let act (σ : Equiv.Perm (HomogeneousAdditionLaw I)) (ω : CMFieldProperties_1 I j) : CMFieldProperties_1 I j := ⟨fun i => σ (ω.1 i), FiniteFamilies_8.PeriodKernelBounds.period_kernel_bounds_perm_1 ω.2 σ⟩
  refine ⟨⟨act τ, act τ.symm, fun ω => Subtype.ext (funext fun i => τ.symm_apply_apply _),
    fun ω => Subtype.ext (funext fun i => τ.apply_symm_apply _)⟩, fun Y ω ω' => ?_⟩
  rw [CMFieldProperties_1.scaled_pair_sum_eq_iff, CMFieldProperties_1.scaled_pair_sum_eq_iff]
  refine forall_congr' fun i => ?_
  change (Y.move g) (exists_countable_compatible_extension I (τ (ω.1 i))) (exists_countable_compatible_extension I (τ (ω'.1 i))) ↔ _
  rw [hτ, hτ, coefficient_order_condition.move_iff_1, g.symm_apply_apply, g.symm_apply_apply]

theorem renaming_mono {g : Equiv.Perm (local_residue_space indexed_three_by_three_matrix)} (hg : Renaming g I) (h : I ⊆ J) : Renaming g J :=
  coefficient_order_condition.renaming_mono hg h

end Ari_102.FiniteConfigurations
