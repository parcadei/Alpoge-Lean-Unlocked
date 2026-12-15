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
instance (I : Finset indexed_three_by_three_matrix) (j : ℕ) : DecidableEq (CMFieldProperties_1 I j) :=
  inferInstanceAs (DecidableEq {_ω // _})

abbrev AdmissibleSequenceBounds (I : Finset indexed_three_by_three_matrix) (j : ℕ) : Type := Fin (2 ^ j) → Finset (HomogeneousAdditionLaw I)

variable {I J : Finset indexed_three_by_three_matrix} {j : ℕ}

open Classical in
def exists_multiple_of_eigenvalue_mem (Y : RelationTerm indexed_three_by_three_matrix) (a : HomogeneousAdditionLaw I) : Finset (HomogeneousAdditionLaw I) :=
  univ.filter fun b => Y (exists_countable_compatible_extension I a) (exists_countable_compatible_extension I b)

def CMFieldProperties_1.scaled_pair_sum (Y : RelationTerm indexed_three_by_three_matrix) (ω : CMFieldProperties_1 I j) : AdmissibleSequenceBounds I j := fun i => exists_multiple_of_eigenvalue_mem Y (ω.1 i)

def relation_term_bound (Y : RelationTerm indexed_three_by_three_matrix) (I : Finset indexed_three_by_three_matrix) (j : ℕ) : ℝ :=
  Real.log #(univ.image (CMFieldProperties_1.scaled_pair_sum Y : CMFieldProperties_1 I j → AdmissibleSequenceBounds I j))

def CompatibleLieEmbedding (I : Finset indexed_three_by_three_matrix) (j : ℕ) : ℝ := Real.log (Fintype.card (CMFieldProperties_1 I j))

def det_scaled_evaluations_eq_smul (j : ℕ) : ℝ := √(2 / 2 ^ j)

def configuration_statistic (x : configuration_space indexed_three_by_three_matrix) (I : Finset indexed_three_by_three_matrix) (j : ℕ) : ℝ :=
  det_scaled_evaluations_eq_smul j / 2 * ∫ t in Set.Ioi (0 : ℝ), relation_term_bound (x t) I j

def configuration_level_condition (x : configuration_space indexed_three_by_three_matrix) (E : Finset ℝ) : Prop :=
  (∀ e ∈ E, 0 < e) ∧ ∀ s t, 0 < s → s ≤ t → (∀ e ∈ E, e < s ∨ t ≤ e) → x s = x t

theorem CMFieldProperties_1.smul_mem_of_projector_data (g : Equiv.Perm (Fin (2 ^ j))) (ω : CMFieldProperties_1 I j) (a : HomogeneousAdditionLaw I) :
    #{i | ω.1 (g⁻¹ i) = a} * Fintype.card (HomogeneousAdditionLaw I) = 2 ^ j :=
  FiniteFamilies_8.PeriodKernelBounds.period_kernel_bounds_perm ω.2 g⁻¹ a

instance : MulAction (Equiv.Perm (Fin (2 ^ j))) (CMFieldProperties_1 I j) where
  smul g ω := ⟨fun i => ω.1 (g⁻¹ i), ω.smul_mem_of_projector_data g⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem CMFieldProperties_1.smul_eq_conjugation (g : Equiv.Perm (Fin (2 ^ j))) (ω : CMFieldProperties_1 I j) (i) :
    (g • ω).1 i = ω.1 (g⁻¹ i) := rfl

theorem CMFieldProperties_1.scaled_pair_sum_smul (Y : RelationTerm indexed_three_by_three_matrix) (g : Equiv.Perm (Fin (2 ^ j))) (ω : CMFieldProperties_1 I j) :
    (g • ω).scaled_pair_sum Y = fun i => ω.scaled_pair_sum Y (g⁻¹ i) := rfl

theorem CMFieldProperties_1.integral_coeff_eval_bound (h : I ⊆ J) (ω : CMFieldProperties_1 J j) (a : HomogeneousAdditionLaw I) :
    #{i | (fun n : I => ω.1 i ⟨n, h n.2⟩) = a} * Fintype.card (HomogeneousAdditionLaw I) = 2 ^ j :=
  FiniteFamilies_8.PeriodKernelBounds.map (A := HomogeneousAdditionLaw J) (B := HomogeneousAdditionLaw I) (r := fun b (n : I) => b ⟨n, h n.2⟩)
    ω.2 (FiniteFamilies_8.period_kernel_bounds_restrict (X := fun n : indexed_three_by_three_matrix => Fin (SizedAtLeastTwo.size n)) h) a

def CMFieldProperties_1.exists_residue_specialization (h : I ⊆ J) (ω : CMFieldProperties_1 J j) : CMFieldProperties_1 I j :=
  ⟨fun i n => ω.1 i ⟨n, h n.2⟩, ω.integral_coeff_eval_bound h⟩

private theorem card_pow_eq_mul_card_addition_law (h : #I ≤ j) :
    Fintype.card (Fin (2 ^ j)) = 2 ^ (j - #I) * Fintype.card (HomogeneousAdditionLaw I) := by
  have : ∀ n : I, Fintype.card (Fin (SizedAtLeastTwo.size (n : indexed_three_by_three_matrix))) = 2 := fun _ => Fintype.card_fin 2
  rw [Fintype.card_fin, Fintype.card_pi, Finset.prod_congr rfl fun n _ => this n, prod_const,
    card_univ, Fintype.card_coe, ← pow_add, Nat.sub_add_cancel h]

private theorem compatible_extension_apply (a : HomogeneousAdditionLaw I) (n : I) : exists_countable_compatible_extension I a n = a n := by
  simp [exists_countable_compatible_extension]

private theorem compatible_extension_injective : Function.Injective (exists_countable_compatible_extension I : HomogeneousAdditionLaw I → local_residue_space indexed_three_by_three_matrix) :=
  fun a b h => funext fun n => by simpa [compatible_extension_apply] using congrFun h n

private theorem image_eq_iff_sub_mem_low {Y : RelationTerm indexed_three_by_three_matrix} {a b : HomogeneousAdditionLaw I} :
    exists_multiple_of_eigenvalue_mem Y a = exists_multiple_of_eigenvalue_mem Y b ↔ Y (exists_countable_compatible_extension I a) (exists_countable_compatible_extension I b) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hb : b ∈ exists_multiple_of_eigenvalue_mem Y b := by simp [exists_multiple_of_eigenvalue_mem]
    rw [← h] at hb
    simpa [exists_multiple_of_eigenvalue_mem] using hb
  · ext c
    simp only [exists_multiple_of_eigenvalue_mem, mem_filter, mem_univ, true_and]
    exact ⟨Y.trans' (Y.symm' h), Y.trans' h⟩

private theorem CMFieldProperties_1.scaled_pair_sum_eq_iff {Y : RelationTerm indexed_three_by_three_matrix} {ω ω' : CMFieldProperties_1 I j} :
    ω.scaled_pair_sum Y = ω'.scaled_pair_sum Y ↔ ∀ i, Y (exists_countable_compatible_extension I (ω.1 i)) (exists_countable_compatible_extension I (ω'.1 i)) := by
  simp only [CMFieldProperties_1.scaled_pair_sum, funext_iff, image_eq_iff_sub_mem_low]

theorem CMFieldProperties_1.nonempty_blowup_comparison (h : #I ≤ j) : Nonempty (CMFieldProperties_1 I j) := by
  obtain ⟨ω, hω⟩ := FiniteFamilies_8.exists_period_kernel_of_card_multiple (card_pow_eq_mul_card_addition_law h)
  exact ⟨⟨ω, fun a => (hω a).trans (Fintype.card_fin _)⟩⟩

instance : MulAction.IsPretransitive (Equiv.Perm (Fin (2 ^ j))) (CMFieldProperties_1 I j) where
  exists_smul_eq ω ω' := by
    obtain ⟨σ, hσ⟩ := FiniteFamilies_8.PeriodKernelBounds.exists_perm_of_card_eq ω.2 ω'.2
    exact ⟨σ⁻¹, Subtype.ext (funext hσ)⟩

theorem exists_configuration_levels {x : configuration_space indexed_three_by_three_matrix} (hx : x.EventualResidueModel) : ∃ E, configuration_level_condition x E := by
  obtain ⟨I, hI⟩ := hx
  classical
  refine ⟨(hI.finite.toFinset.image fun Y => sSup {u | x u = Y}).filter (0 < ·),
    fun e he => (mem_filter.1 he).2, fun s t hs hst hE => by_contra fun eva_108 => ?_⟩
  obtain ⟨ε, hε, hc⟩ := hI.left t
  have valuation_polynomial_data : ∀ u, x u = x s → u ≤ t - ε := fun u hu => by
    by_contra hlt
    rcases le_or_gt u t with hut | htu
    · exact eva_108 (hu.symm.trans (hc u ⟨by linarith, hut⟩))
    · exact eva_108 (le_antisymm (hI.mono hst) ((hI.mono htu.le).trans hu.le))
  have h1 : s ≤ sSup {u | x u = x s} := le_csSup ⟨t - ε, valuation_polynomial_data⟩ rfl
  have h2 : sSup {u | x u = x s} ≤ t - ε := csSup_le ⟨s, rfl⟩ valuation_polynomial_data
  rcases hE _ (mem_filter.2 ⟨mem_image.2 ⟨x s, by simp, rfl⟩, hs.trans_le h1⟩) with h | h <;>
    linarith

theorem configuration_level_condition.mono {x : configuration_space indexed_three_by_three_matrix} {E E' : Finset ℝ} (h : configuration_level_condition x E) (hE : E ⊆ E')
    (h' : ∀ e ∈ E', 0 < e) : configuration_level_condition x E' :=
  ⟨h', fun s t hs hst hle_121 => h.2 s t hs hst fun e he => hle_121 e (hE he)⟩

theorem CMFieldProperties_1.scaled_pair_sum_bot : Function.Injective (CMFieldProperties_1.scaled_pair_sum ⊥ : CMFieldProperties_1 I j → AdmissibleSequenceBounds I j) :=
  fun _ _ h => Subtype.ext (funext fun i => compatible_extension_injective (CMFieldProperties_1.scaled_pair_sum_eq_iff.1 h i))

theorem CMFieldProperties_1.scaled_pair_sum_congr {Y Y' : RelationTerm indexed_three_by_three_matrix} (h : Y ≤ Y') {ω ω' : CMFieldProperties_1 I j}
    (e : ω.scaled_pair_sum Y = ω'.scaled_pair_sum Y) : ω.scaled_pair_sum Y' = ω'.scaled_pair_sum Y' :=
  CMFieldProperties_1.scaled_pair_sum_eq_iff.2 fun i => h (CMFieldProperties_1.scaled_pair_sum_eq_iff.1 e i)

theorem CMFieldProperties_1.specialized_pair_sum_congr (h : I ⊆ J) {Y : RelationTerm indexed_three_by_three_matrix} (hY : Y.power_series_evaluation_condition I) (ω ω' : CMFieldProperties_1 J j) :
    ω.scaled_pair_sum Y = ω'.scaled_pair_sum Y ↔ (ω.exists_residue_specialization h).scaled_pair_sum Y = (ω'.exists_residue_specialization h).scaled_pair_sum Y := by
  have k : ∀ b : HomogeneousAdditionLaw J, Y (exists_countable_compatible_extension J b) (exists_countable_compatible_extension I fun n : I => b ⟨n, h n.2⟩) :=
    fun b => hY (coefficient_order_condition.invariant_pair_approximation_iff.2 fun n hn => by simp [exists_countable_compatible_extension, hn, h hn])
  simp only [CMFieldProperties_1.scaled_pair_sum_eq_iff]
  exact forall_congr' fun i => ⟨fun e => Y.trans' (Y.symm' (k _)) (Y.trans' e (k _)),
    fun e => Y.trans' (k _) (Y.trans' e (Y.symm' (k _)))⟩

theorem relation_bound_top : relation_term_bound ⊤ I j = 0 := by
  have : #(univ.image (CMFieldProperties_1.scaled_pair_sum ⊤ : CMFieldProperties_1 I j → AdmissibleSequenceBounds I j)) ≤ 1 := card_le_one.2 (by
    simp only [mem_image, mem_univ, true_and]
    rintro _ ⟨ω, rfl⟩ _ ⟨ω', rfl⟩
    exact CMFieldProperties_1.scaled_pair_sum_eq_iff.2 fun _ => trivial)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with h | h <;> simp [relation_term_bound, h]

theorem exists_uniform_relation_error (I : Finset indexed_three_by_three_matrix) : ∃ C : ℝ, ∀ (Y : RelationTerm indexed_three_by_three_matrix) (j : ℕ), #I ≤ j →
    |relation_term_bound Y I j - 2 ^ j * exists_uniform_residue_bound I Y| ≤ C * (j + 1) := by
  refine ⟨Fintype.card (HomogeneousAdditionLaw I), fun Y j h => ?_⟩
  have key := FiniteFamilies_8.log_card_fibers_entropy_bound (by positivity) (card_pow_eq_mul_card_addition_law h) (exists_multiple_of_eigenvalue_mem Y)
  have e2 : ∀ a : HomogeneousAdditionLaw I, ({b | exists_multiple_of_eigenvalue_mem Y b = exists_multiple_of_eigenvalue_mem Y a} : Finset _) = exists_multiple_of_eigenvalue_mem Y a := fun a => by
    ext b; rw [mem_filter, image_eq_iff_sub_mem_low]; simp [exists_multiple_of_eigenvalue_mem, Y.comm']
  simp only [e2, Fintype.card_fin] at key
  have e1 : univ.image (CMFieldProperties_1.scaled_pair_sum Y : CMFieldProperties_1 I j → AdmissibleSequenceBounds I j) =
      (FiniteFamilies_8.differential_membership_iff _ _ (2 ^ j)).image (exists_multiple_of_eigenvalue_mem Y ∘ ·) := by
    ext L
    simp only [mem_image, mem_univ, true_and, FiniteFamilies_8.mem_words_iff]
    exact ⟨fun ⟨ω, h⟩ => ⟨ω.1, ω.2, h⟩, fun ⟨ω, hω, h⟩ => ⟨⟨ω, hω⟩, h⟩⟩
  have hl : Real.log ((2 ^ (j - #I) : ℕ) : ℝ) ≤ j := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have := Real.log_two_lt_d9
    have : ((j - #I : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le j #I
    calc ((j - #I : ℕ) : ℝ) * Real.log 2 ≤ (j - #I : ℕ) * 1 :=
          mul_le_mul_of_nonneg_left (by norm_num at *; linarith) (Nat.cast_nonneg _)
      _ ≤ j := by linarith
  have spe_100 : exists_uniform_residue_bound I Y = univ.expect fun a => -Real.log ((exists_multiple_of_eigenvalue_mem Y a).dens : ℝ) := rfl
  rw [relation_term_bound, e1, spe_100]
  rw [Nat.cast_pow, Nat.cast_ofNat] at key
  exact key.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

theorem configuration_statistic_eq_half {x : configuration_space indexed_three_by_three_matrix} (hx : x.EventualResidueModel) {n : ℕ} (e : Fin (n + 1) → ℝ)
    (he : StrictMono e) (h0 : e 0 = 0)
    (hE : configuration_level_condition x (univ.image fun α : Fin n => e α.succ)) (I : Finset indexed_three_by_three_matrix) (j : ℕ) :
    configuration_statistic x I j =
      det_scaled_evaluations_eq_smul j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * relation_term_bound (x (e α.succ)) I j := by
  obtain ⟨I', hI⟩ := hx
  have hb : ∀ s t, 0 < s → s ≤ t → (∀ β : Fin n, e β.succ < s ∨ t ≤ e β.succ) → x s = x t :=
    fun s t hs hst h => hE.2 s t hs hst fun _ hu => by
      obtain ⟨β, -, rfl⟩ := mem_image.1 hu
      exact h β
  unfold configuration_statistic
  rw [← h0, (FiniteFamilies_8.integral_step_function_on_ray e he.monotone _ (fun α t ht => ?_)
    fun t ht => ?_).2]
  · have := he.monotone (Fin.zero_le α.castSucc)
    rw [hb t _ (by linarith [ht.1]) ht.2 fun β => ?_]
    rcases lt_or_ge β α with hβ | hβ
    · exact Or.inl ((he.monotone (Fin.succ_le_castSucc_iff.2 hβ)).trans_lt ht.1)
    · exact Or.inr (he.monotone (Fin.succ_le_succ_iff.2 hβ))
  · obtain ⟨t0, exc_101⟩ := hI.high
    have := he.monotone (Fin.zero_le (Fin.last n))
    rw [hb t (max t t0) (by linarith) (le_max_left _ _)
      fun β => Or.inl ((he.monotone (Fin.le_last _)).trans_lt ht),
      top_unique (exc_101.ge.trans (hI.mono (le_max_right _ _))), relation_bound_top]

theorem linear_independent_of_local_matrix (hj : #I ≤ j) {q : ℕ} (Y : Fin (q + 1) → RelationTerm indexed_three_by_three_matrix) (hY : Monotone Y)
    (h0 : Y 0 ≤ exists_integral_tuple_of_valuation_bound I) (hq : Y (Fin.last q) = ⊤) :
    ∃ (n : Fin q → ℕ) (e : CMFieldProperties_1 I j ≃ ∀ i, Fin (n i)),
      (∀ i, Real.log (n i) = relation_term_bound (Y i.castSucc) I j - relation_term_bound (Y i.succ) I j) ∧
      ∀ m ω ω', ω.scaled_pair_sum (Y m) = ω'.scaled_pair_sum (Y m) ↔ ∀ i : Fin q, m ≤ i.castSucc → e ω i = e ω' i := by
  have := CMFieldProperties_1.nonempty_blowup_comparison hj
  obtain ⟨n, e, hn, he⟩ := FiniteFamilies_8.linear_independent_of_local_matrix (X := CMFieldProperties_1 I j)
    (G := Equiv.Perm (Fin (2 ^ j))) (fun m => CMFieldProperties_1.scaled_pair_sum (Y m))
    (fun m g ω ω' => by
      show (g • ω).scaled_pair_sum (Y m) = (g • ω').scaled_pair_sum (Y m) ↔ ω.scaled_pair_sum (Y m) = ω'.scaled_pair_sum (Y m)
      rw [CMFieldProperties_1.scaled_pair_sum_eq_iff, CMFieldProperties_1.scaled_pair_sum_eq_iff]
      exact ⟨fun h i => by simpa [CMFieldProperties_1.smul_eq_conjugation] using h (g i), fun h i => h _⟩)
    (fun _ _ _ => CMFieldProperties_1.scaled_pair_sum_congr (hY Fin.castSucc_lt_succ.le))
    (fun ω ω' h => Subtype.ext (funext fun i => funext fun a => by
      simpa [compatible_extension_apply] using coefficient_order_condition.invariant_pair_approximation_iff.1 (h0 (CMFieldProperties_1.scaled_pair_sum_eq_iff.1 h i)) a a.2))
    (fun ω ω' => by rw [hq]; exact CMFieldProperties_1.scaled_pair_sum_eq_iff.2 fun _ => trivial)
  refine ⟨n, e, fun i => ?_, he⟩
  have pos : ∀ m, 0 < #(univ.image (CMFieldProperties_1.scaled_pair_sum (Y m) : CMFieldProperties_1 I j → AdmissibleSequenceBounds I j)) :=
    fun _ => (univ_nonempty.image _).card_pos
  have h := hn i
  have hni : n i ≠ 0 := fun h' => (pos i.castSucc).ne' (by rw [h, h', zero_mul])
  rw [relation_term_bound, relation_term_bound, h, Nat.cast_mul, Real.log_mul (by exact_mod_cast hni)
    (by exact_mod_cast (pos _).ne'), add_sub_cancel_right]

private theorem extension_equivariant {g : Equiv.Perm (local_residue_space indexed_three_by_three_matrix)} (hg : Renaming g I) :
    ∃ τ : Equiv.Perm (HomogeneousAdditionLaw I), ∀ a, exists_countable_compatible_extension I (τ a) = g (exists_countable_compatible_extension I a) := by
  have key : ∀ a : HomogeneousAdditionLaw I, exists_countable_compatible_extension I (fun n : I => g (exists_countable_compatible_extension I a) n) = g (exists_countable_compatible_extension I a) :=
    fun a => funext fun n => by
      by_cases hn : n ∈ I
      · simp [exists_countable_compatible_extension, hn]
      · simp [exists_countable_compatible_extension, hn, coefficient_order_condition.uniform_criterion_iff_congruent.1 (hg.1 (exists_countable_compatible_extension I a)) n hn]
  have inj : Function.Injective fun a : HomogeneousAdditionLaw I => fun n : I => g (exists_countable_compatible_extension I a) n :=
    fun a b h => compatible_extension_injective (g.injective (by
      rw [← key a, ← key b]; exact congrArg (exists_countable_compatible_extension I) h))
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj), key⟩

theorem scaled_pair_sum_move_iff {g : Equiv.Perm (local_residue_space indexed_three_by_three_matrix)} (hg : Renaming g I) (j : ℕ) :
    ∃ e : CMFieldProperties_1 I j ≃ CMFieldProperties_1 I j, ∀ (Y : RelationTerm indexed_three_by_three_matrix) ω ω',
      (e ω).scaled_pair_sum (Y.move g) = (e ω').scaled_pair_sum (Y.move g) ↔ ω.scaled_pair_sum Y = ω'.scaled_pair_sum Y := by
  obtain ⟨τ, hτ⟩ := extension_equivariant hg
  let f (τ : Equiv.Perm (HomogeneousAdditionLaw I)) (ω : CMFieldProperties_1 I j) : CMFieldProperties_1 I j :=
    ⟨fun i => τ (ω.1 i), FiniteFamilies_8.PeriodKernelBounds.period_kernel_bounds_perm_1 ω.2 τ⟩
  let e : CMFieldProperties_1 I j ≃ CMFieldProperties_1 I j := ⟨f τ, f τ.symm,
    fun ω => Subtype.ext (funext fun _ => τ.symm_apply_apply _),
    fun ω => Subtype.ext (funext fun _ => τ.apply_symm_apply _)⟩
  have he : ∀ ω i, (e ω).1 i = τ (ω.1 i) := fun _ _ => rfl
  exact ⟨e, fun Y ω ω' => by
    simp only [CMFieldProperties_1.scaled_pair_sum_eq_iff, he, hτ, coefficient_order_condition.move_iff_1, Equiv.symm_apply_apply]⟩

theorem renaming_mono {g : Equiv.Perm (local_residue_space indexed_three_by_three_matrix)} (hg : Renaming g I) (h : I ⊆ J) :
    Renaming g J :=
  coefficient_order_condition.renaming_mono hg h

end Ari_102.FiniteConfigurations
