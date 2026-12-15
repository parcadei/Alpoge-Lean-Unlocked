module

public import P.ExistsCountableCompatibleExtension_M76425
public import P.BasePowMono_M19577

@[expose] public section

open scoped ENNReal
noncomputable section
namespace Ari_102.weighted_tuple_condition
open int_102 int_102.Sub
universe u
variable {R : Type} [CommRing R] {M : int_102.{u} R} (P : ℕ → M.Sub Unit) {ι κ : Type}

def local_bound_matrix_image (q : ℕ) : Submodule R M.W := (P q).1.comap (LinearMap.pi fun _ => LinearMap.id)

abbrev submodule_comparison : Type u := ∀ q, M.W ⧸ local_bound_matrix_image P q

def exists_prime_le_of_derivative_det_not_mem (ι : Type) : (ℕ → ι → M.W) →ₗ[R] ι → submodule_comparison P where
  toFun y k q := Submodule.Quotient.mk (y q k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem descend_relation_surjective : Function.Surjective (exists_prime_le_of_derivative_det_not_mem P ι) := fun x => by
  choose y hy using fun q k => Submodule.Quotient.mk_surjective (local_bound_matrix_image P q) (x k q)
  exact ⟨y, funext fun k => funext fun q => hy q k⟩

def shift_sample (A : ℕ → M.Sub ι) : Submodule R (ι → submodule_comparison P) :=
  (Submodule.pi Set.univ fun q => (A q).1).map (exists_prime_le_of_derivative_det_not_mem P ι)

theorem descended_element_mem_shift_sample {A : ℕ → M.Sub ι} {y : ℕ → ι → M.W} (h : ∀ q, y q ∈ (A q).1) : exists_prime_le_of_derivative_det_not_mem P ι y ∈ shift_sample P A :=
  ⟨y, fun q _ => h q, rfl⟩

variable [Fintype ι] [Fintype κ]

omit [Fintype κ] in
theorem descend_relation_action (t : Matrix κ ι R) (y : ℕ → ι → M.W) :
    arithmeticAction_1 (submodule_comparison P) t (exists_prime_le_of_derivative_det_not_mem P ι y) = exists_prime_le_of_derivative_det_not_mem P κ fun q => arithmeticAction_1 M.W t (y q) := by
  funext k q
  simp only [binary_map_apply_eq_sum, Finset.sum_apply, Pi.smul_apply]
  exact (map_sum (local_bound_matrix_image P q).mkQ (fun i => t k i • y q i) Finset.univ).symm

theorem descend_eq_iff_sub_mem_pow {y z : ℕ → ι → M.W} : exists_prime_le_of_derivative_det_not_mem P ι y = exists_prime_le_of_derivative_det_not_mem P ι z ↔ ∀ q, y q - z q ∈ ((P q).pow ι).1 := by
  simp only [funext_iff, aeval_mem_submodule_pow]
  exact forall_comm.trans (forall₂_congr fun q k => Submodule.Quotient.eq _)

theorem descend_mem_shift_sample_iff {A : ℕ → M.Sub ι} {y : ℕ → ι → M.W} :
    exists_prime_le_of_derivative_det_not_mem P ι y ∈ shift_sample P A ↔ ∀ q, y q ∈ (A q ⊔ (P q).pow ι).1 := by
  constructor
  · rintro ⟨z, hz, e⟩ q
    exact mem_adjoin_inv_iff_mul_pow_mem.2 ⟨z q, hz q trivial, _, (descend_eq_iff_sub_mem_pow P).1 e.symm q, add_sub_cancel _ _⟩
  · intro h
    choose a ha p hp e using fun q => mem_adjoin_inv_iff_mul_pow_mem.1 (h q)
    refine ⟨a, fun q _ => ha q, ((descend_eq_iff_sub_mem_pow P).2 fun q => ?_).symm⟩
    rw [← e, add_sub_cancel_left]
    exact hp q

theorem shift_sample_le_iff_1 {A B : ℕ → M.Sub ι} : shift_sample P A ≤ shift_sample P B ↔ ∀ q, A q ≤ B q ⊔ (P q).pow ι := by
  constructor
  · intro h q y hy
    have hA : ∀ q', (Pi.single q y : ℕ → ι → M.W) q' ∈ (A q').1 := fun q' => by
      by_cases e : q' = q
      · rwa [e, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne e]
        exact (A q').1.zero_mem
    simpa only [Pi.single_eq_same] using (descend_mem_shift_sample_iff P).1 (h (descended_element_mem_shift_sample P hA)) q
  · rintro h _ ⟨y, hy, rfl⟩
    exact (descend_mem_shift_sample_iff P).2 fun q => h q (hy q trivial)

theorem shift_sample_sup_power (A : ℕ → M.Sub ι) : shift_sample P (fun q => A q ⊔ (P q).pow ι) = shift_sample P A :=
  le_antisymm ((shift_sample_le_iff_1 P).2 fun _ => le_rfl) ((shift_sample_le_iff_1 P).2 fun _ => le_sup_left.trans le_sup_left)

theorem shift_sample_bot : shift_sample P (fun _ => (⊥ : M.Sub ι)) = ⊥ := by
  refine bot_unique ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [show y = 0 from funext fun q => Sub.mem_bot_of_empty_variables.1 (hy q trivial), map_zero]
  exact Submodule.zero_mem _

theorem shift_sample_sup (A B : ℕ → M.Sub ι) : shift_sample P (fun q => A q ⊔ B q) = shift_sample P A ⊔ shift_sample P B := by
  refine le_antisymm ?_ (sup_le ((shift_sample_le_iff_1 P).2 fun _ => le_sup_left.trans le_sup_left)
    ((shift_sample_le_iff_1 P).2 fun _ => le_sup_right.trans le_sup_left))
  rintro _ ⟨y, hy, rfl⟩
  choose a ha b hb e using fun q => mem_adjoin_inv_iff_mul_pow_mem.1 (hy q trivial)
  rw [show y = a + b from funext fun q => (e q).symm, map_add]
  exact Submodule.add_mem_sup (descended_element_mem_shift_sample P ha) (descended_element_mem_shift_sample P hb)

theorem shift_sample_map (t : Matrix κ ι R) (A : ℕ → M.Sub ι) :
    shift_sample P (fun q => (A q).map t) = (shift_sample P A).map (arithmeticAction_1 (submodule_comparison P) t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    choose a ha e using fun q => variable_pow_eq_sum_iff_map.1 (hy q trivial)
    exact ⟨_, descended_element_mem_shift_sample P ha, by rw [descend_relation_action, funext e]⟩
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [descend_relation_action]
    exact descended_element_mem_shift_sample P fun q => ⟨_, hy q trivial, rfl⟩

structure PowerDominatingFiltration (A : ℕ → M.Sub ι) : Prop where
  anti : Antitone A
  ge : ∀ q, (P q).pow ι ≤ A q

variable {P} {A B : ℕ → M.Sub ι} {C : ℕ → M.Sub κ}

theorem PowerDominatingFiltration.sup_pow_eq_pow_sup (hA : PowerDominatingFiltration P A) (q : ℕ) : A q ⊔ (P q).pow ι = A q := sup_eq_left.2 (hA.ge q)

theorem PowerDominatingFiltration.log_quadratic_bound (hA : PowerDominatingFiltration P A) (hB : PowerDominatingFiltration P B) : PowerDominatingFiltration P fun q => A q ⊓ B q :=
  ⟨hA.anti.inf hB.anti, fun q => le_inf (hA.ge q) (hB.ge q)⟩

theorem PowerDominatingFiltration.exi_108 (t : Matrix κ ι R) (hC : PowerDominatingFiltration P C) : PowerDominatingFiltration P fun q => (C q).exi_108 t :=
  ⟨fun _ _ h => monotone_setoid_comap t (hC.anti h), fun q => map_le_iff_le_comap_2.1 ((map_pow_le_pow_1 t _).trans (hC.ge q))⟩

theorem power_dominating_sup (hP : Antitone P) (hA : Antitone A) : PowerDominatingFiltration P fun q => A q ⊔ (P q).pow ι :=
  ⟨fun _ _ h => sup_le_sup (hA h) (span_insert_one_pow_mono (hP h)), fun _ => le_sup_right⟩

theorem shift_sample_inf (hA : PowerDominatingFiltration P A) (hB : PowerDominatingFiltration P B) :
    shift_sample P (fun q => A q ⊓ B q) = shift_sample P A ⊓ shift_sample P B := by
  ext x
  obtain ⟨y, rfl⟩ := descend_relation_surjective P x
  simp only [Submodule.mem_inf, descend_mem_shift_sample_iff, (hA.log_quadratic_bound hB).sup_pow_eq_pow_sup, hA.sup_pow_eq_pow_sup, hB.sup_pow_eq_pow_sup, mem_inf_iff_1, forall_and]

theorem shift_sample_comap (t : Matrix κ ι R) (hC : PowerDominatingFiltration P C) :
    shift_sample P (fun q => (C q).exi_108 t) = (shift_sample P C).comap (arithmeticAction_1 (submodule_comparison P) t) := by
  ext x
  obtain ⟨y, rfl⟩ := descend_relation_surjective P x
  simp only [Submodule.mem_comap, descend_relation_action, descend_mem_shift_sample_iff, (hC.exi_108 t).sup_pow_eq_pow_sup, hC.sup_pow_eq_pow_sup, mem_matrix_preimage_iff]

variable (P) in
def matrix_abs_value (ι : Type) : Set (Submodule R (ι → submodule_comparison P)) :=
  {S | ∃ A : ℕ → M.Sub ι, (Antitone fun q => (A q).1) ∧ shift_sample P A = S}

theorem exists_filtration_of_mem_image (hP : Antitone P) {S : Submodule R (ι → submodule_comparison P)} (h : S ∈ matrix_abs_value P ι) :
    ∃ A, PowerDominatingFiltration P A ∧ shift_sample P A = S := by
  obtain ⟨A, hA, rfl⟩ := h
  exact ⟨_, power_dominating_sup hP hA, shift_sample_sup_power P A⟩

theorem restricted_submodule_family_axioms (hP : Antitone P) : SubmoduleFamilyAxioms R (submodule_comparison P) (matrix_abs_value P) where
  bot_mem _ _ := ⟨fun _ => ⊥, antitone_const, shift_sample_bot P⟩
  inf_mem hS hT := by
    obtain ⟨A, hA, rfl⟩ := exists_filtration_of_mem_image hP hS
    obtain ⟨B, hB, rfl⟩ := exists_filtration_of_mem_image hP hT
    exact ⟨_, (hA.log_quadratic_bound hB).anti, shift_sample_inf hA hB⟩
  sup_mem := by
    rintro _ _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨_, hA.sup hB, shift_sample_sup P A B⟩
  map_mem t := by
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨_, fun _ _ h => map_monomial_1 t (hA h), shift_sample_map P t A⟩
  mem_comap_of_mem_fixed t _ hT := by
    obtain ⟨B, hB, rfl⟩ := exists_filtration_of_mem_image hP hT
    exact ⟨_, (hB.exi_108 t).anti, shift_sample_comap t hB⟩

abbrev exists_bounded_rational_witness (hP : Antitone P) : int_102.{u} R := int_102.reindex_bounded_family (submodule_comparison P) (matrix_abs_value P) (restricted_submodule_family_axioms hP)

variable (hP : Antitone P)

def mk (A : ℕ → M.Sub ι) (hA : Antitone A) : (exists_bounded_rational_witness hP).Sub ι := ⟨shift_sample P A, A, hA, rfl⟩

def tow (S : (exists_bounded_rational_witness hP).Sub ι) : ℕ → M.Sub ι := (exists_filtration_of_mem_image hP S.2).choose

theorem tower_matrix_structure (S : (exists_bounded_rational_witness hP).Sub ι) : PowerDominatingFiltration P (tow hP S) := (exists_filtration_of_mem_image hP S.2).choose_spec.1

theorem shift_sample_recovers_subobject (S : (exists_bounded_rational_witness hP).Sub ι) : shift_sample P (tow hP S) = S.1 := (exists_filtration_of_mem_image hP S.2).choose_spec.2

theorem tower_of_shift_sample {S : (exists_bounded_rational_witness hP).Sub ι} (h : shift_sample P A = S.1) (q : ℕ) : tow hP S q = A q ⊔ (P q).pow ι := by
  rw [← shift_sample_recovers_subobject] at h
  refine le_antisymm ((shift_sample_le_iff_1 P).1 h.ge q) (sup_le ?_ ((tower_matrix_structure hP S).ge q))
  exact ((shift_sample_le_iff_1 P).1 h.le q).trans ((tower_matrix_structure hP S).sup_pow_eq_pow_sup q).le

theorem tow_mono {S T : (exists_bounded_rational_witness hP).Sub ι} (h : S ≤ T) (q : ℕ) : tow hP S q ≤ tow hP T q := by
  have h' : shift_sample P (tow hP S) ≤ shift_sample P (tow hP T) := by rwa [shift_sample_recovers_subobject, shift_sample_recovers_subobject]
  exact ((shift_sample_le_iff_1 P).1 h' q).trans ((tower_matrix_structure hP T).sup_pow_eq_pow_sup q).le

theorem tower_inf (S T : (exists_bounded_rational_witness hP).Sub ι) (q : ℕ) : tow hP (S ⊓ T) q = tow hP S q ⊓ tow hP T q := by
  have hS := tower_matrix_structure hP S
  have hT := tower_matrix_structure hP T
  rw [tower_of_shift_sample hP (A := fun q => tow hP S q ⊓ tow hP T q) (by rw [shift_sample_inf hS hT, shift_sample_recovers_subobject, shift_sample_recovers_subobject]; rfl),
    (hS.log_quadratic_bound hT).sup_pow_eq_pow_sup]

theorem tower_matrix_preimage (t : Matrix κ ι R) (T : (exists_bounded_rational_witness hP).Sub κ) (q : ℕ) :
    tow hP (T.exi_108 t) q = (tow hP T q).exi_108 t := by
  have hT := tower_matrix_structure hP T
  rw [tower_of_shift_sample hP (A := fun q => (tow hP T q).exi_108 t) (by rw [shift_sample_comap t hT, shift_sample_recovers_subobject]; rfl),
    (hT.exi_108 t).sup_pow_eq_pow_sup]

theorem tower_map_sup (t : Matrix κ ι R) (S : (exists_bounded_rational_witness hP).Sub ι) (T : (exists_bounded_rational_witness hP).Sub κ) (q : ℕ) :
    tow hP (S.map t ⊔ T) q = (tow hP S q).map t ⊔ tow hP T q := by
  rw [tower_of_shift_sample hP (A := fun q => (tow hP S q).map t ⊔ tow hP T q)
    (by rw [shift_sample_sup, shift_sample_map, shift_sample_recovers_subobject, shift_sample_recovers_subobject]; rfl), sup_assoc, (tower_matrix_structure hP T).sup_pow_eq_pow_sup]

end Ari_102.weighted_tuple_condition
