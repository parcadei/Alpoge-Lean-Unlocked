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
  choose y hy using fun k q => Submodule.Quotient.mk_surjective (local_bound_matrix_image P q) (x k q)
  exact ⟨fun q k => y k q, funext₂ hy⟩

def shift_sample (A : ℕ → M.Sub ι) : Submodule R (ι → submodule_comparison P) :=
  (Submodule.pi Set.univ fun q => (A q).1).map (exists_prime_le_of_derivative_det_not_mem P ι)

theorem descended_element_mem_shift_sample {A : ℕ → M.Sub ι} {y : ℕ → ι → M.W} (h : ∀ q, y q ∈ (A q).1) : exists_prime_le_of_derivative_det_not_mem P ι y ∈ shift_sample P A :=
  Submodule.mem_map_of_mem (Submodule.mem_pi.2 fun q _ => h q)

variable [Fintype ι] [Fintype κ]

omit [Fintype κ] in
theorem descend_relation_action (t : Matrix κ ι R) (y : ℕ → ι → M.W) :
    arithmeticAction_1 (submodule_comparison P) t (exists_prime_le_of_derivative_det_not_mem P ι y) = exists_prime_le_of_derivative_det_not_mem P κ fun q => arithmeticAction_1 M.W t (y q) := by
  funext k q
  simp [exists_prime_le_of_derivative_det_not_mem, binary_map_apply_eq_sum, ← Submodule.mkQ_apply, map_sum]

theorem descend_eq_iff_sub_mem_pow {y z : ℕ → ι → M.W} : exists_prime_le_of_derivative_det_not_mem P ι y = exists_prime_le_of_derivative_det_not_mem P ι z ↔ ∀ q, y q - z q ∈ ((P q).pow ι).1 := by
  refine ⟨fun h q => aeval_mem_submodule_pow.2 fun k => (Submodule.Quotient.eq (local_bound_matrix_image P q)).1 (congrFun (congrFun h k) q),
    fun h => funext₂ fun k q => (Submodule.Quotient.eq (local_bound_matrix_image P q)).2 (aeval_mem_submodule_pow.1 (h q) k)⟩

theorem descend_mem_shift_sample_iff {A : ℕ → M.Sub ι} {y : ℕ → ι → M.W} :
    exists_prime_le_of_derivative_det_not_mem P ι y ∈ shift_sample P A ↔ ∀ q, y q ∈ (A q ⊔ (P q).pow ι).1 := by
  refine ⟨fun ⟨x, hx, e⟩ q => ?_, fun h => ?_⟩
  · exact Submodule.mem_sup.2 ⟨x q, Submodule.mem_pi.1 hx q trivial, y q - x q,
       (descend_eq_iff_sub_mem_pow P).1 e.symm q, add_sub_cancel _ _⟩
  · choose a ha b hb e using fun q => Submodule.mem_sup.1 (h q)
    refine ⟨a, Submodule.mem_pi.2 fun q _ => ha q, ((descend_eq_iff_sub_mem_pow P).2 fun q => ?_).symm⟩
    simpa only [← e q, add_sub_cancel_left] using hb q

theorem shift_sample_le_iff_1 {A B : ℕ → M.Sub ι} : shift_sample P A ≤ shift_sample P B ↔ ∀ q, A q ≤ B q ⊔ (P q).pow ι := by
  constructor
  · intro h q a ha
    simpa using (descend_mem_shift_sample_iff P).1 (h (descended_element_mem_shift_sample P (y := Pi.single q a) fun q' => by
      by_cases e : q' = q <;> simp [e, ha])) q
  · rintro h _ ⟨y, hy, rfl⟩
    exact (descend_mem_shift_sample_iff P).2 fun q => h q (Submodule.mem_pi.1 hy q trivial)

theorem shift_sample_sup_power (A : ℕ → M.Sub ι) : shift_sample P (fun q => A q ⊔ (P q).pow ι) = shift_sample P A :=
  le_antisymm ((shift_sample_le_iff_1 P).2 fun _ => le_rfl) ((shift_sample_le_iff_1 P).2 fun _ => le_sup_left.trans le_sup_left)

theorem shift_sample_bot : shift_sample P (fun _ => (⊥ : M.Sub ι)) = ⊥ := by simp [shift_sample]

theorem shift_sample_sup (A B : ℕ → M.Sub ι) : shift_sample P (fun q => A q ⊔ B q) = shift_sample P A ⊔ shift_sample P B := by
  refine le_antisymm ?_ (sup_le ((shift_sample_le_iff_1 P).2 fun _ => le_sup_left.trans le_sup_left)
    ((shift_sample_le_iff_1 P).2 fun _ => le_sup_right.trans le_sup_left))
  rintro _ ⟨y, hy, rfl⟩
  choose a ha b hb e using fun q => Submodule.mem_sup.1 (Submodule.mem_pi.1 hy q trivial)
  obtain rfl : a + b = y := funext e
  rw [map_add]
  exact Submodule.add_mem_sup (descended_element_mem_shift_sample P ha) (descended_element_mem_shift_sample P hb)

theorem shift_sample_map (t : Matrix κ ι R) (A : ℕ → M.Sub ι) :
    shift_sample P (fun q => (A q).map t) = (shift_sample P A).map (arithmeticAction_1 (submodule_comparison P) t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    choose x hx e using fun q => Sub.variable_pow_eq_sum_iff_map.1 (Submodule.mem_pi.1 hy q trivial)
    rw [← funext e, ← descend_relation_action]
    exact Submodule.mem_map_of_mem (descended_element_mem_shift_sample P hx)
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [descend_relation_action]
    exact descended_element_mem_shift_sample P fun q => Sub.variable_pow_eq_sum_iff_map.2 ⟨x q, Submodule.mem_pi.1 hx q trivial, rfl⟩

structure PowerDominatingFiltration (A : ℕ → M.Sub ι) : Prop where
  anti : Antitone A
  ge : ∀ q, (P q).pow ι ≤ A q

variable {P} {A B : ℕ → M.Sub ι} {C : ℕ → M.Sub κ}

theorem PowerDominatingFiltration.sup_pow_eq_pow_sup (hA : PowerDominatingFiltration P A) (q : ℕ) : A q ⊔ (P q).pow ι = A q := sup_eq_left.2 (hA.ge q)
theorem PowerDominatingFiltration.log_quadratic_bound (hA : PowerDominatingFiltration P A) (hB : PowerDominatingFiltration P B) : PowerDominatingFiltration P fun q => A q ⊓ B q :=
  ⟨fun _ _ h => inf_le_inf (hA.anti h) (hB.anti h), fun q => le_inf (hA.ge q) (hB.ge q)⟩
theorem PowerDominatingFiltration.exi_108 (t : Matrix κ ι R) (hC : PowerDominatingFiltration P C) : PowerDominatingFiltration P fun q => (C q).exi_108 t :=
  ⟨fun _ _ h => Sub.monotone_setoid_comap t (hC.anti h), fun q => map_le_iff_le_comap_2.1 ((map_pow_le_pow_1 t _).trans (hC.ge q))⟩
theorem power_dominating_sup (hP : Antitone P) (hA : Antitone A) : PowerDominatingFiltration P fun q => A q ⊔ (P q).pow ι :=
  ⟨fun _ _ h => sup_le_sup (hA h) (Sub.span_insert_one_pow_mono (hP h)), fun _ => le_sup_right⟩

private theorem shift_sample_le_iff (hB : PowerDominatingFiltration P B) : shift_sample P A ≤ shift_sample P B ↔ ∀ q, A q ≤ B q := by
  simp only [shift_sample_le_iff_1, hB.sup_pow_eq_pow_sup]

private theorem mem_shift_sample_iff (hA : PowerDominatingFiltration P A) {y : ℕ → ι → M.W} : exists_prime_le_of_derivative_det_not_mem P ι y ∈ shift_sample P A ↔ ∀ q, y q ∈ (A q).1 := by
  simp only [descend_mem_shift_sample_iff, hA.sup_pow_eq_pow_sup]

theorem shift_sample_inf (hA : PowerDominatingFiltration P A) (hB : PowerDominatingFiltration P B) :
    shift_sample P (fun q => A q ⊓ B q) = shift_sample P A ⊓ shift_sample P B := by
  refine le_antisymm (le_inf ((shift_sample_le_iff hA).2 fun _ => inf_le_left)
    ((shift_sample_le_iff hB).2 fun _ => inf_le_right)) ?_
  rintro x ⟨h₁, h₂⟩
  obtain ⟨y, rfl⟩ := descend_relation_surjective P x
  exact descended_element_mem_shift_sample P fun q => Submodule.mem_inf.2 ⟨(mem_shift_sample_iff hA).1 h₁ q, (mem_shift_sample_iff hB).1 h₂ q⟩

theorem shift_sample_comap (t : Matrix κ ι R) (hC : PowerDominatingFiltration P C) :
    shift_sample P (fun q => (C q).exi_108 t) = (shift_sample P C).comap (arithmeticAction_1 (submodule_comparison P) t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    rw [Submodule.mem_comap, descend_relation_action]
    exact descended_element_mem_shift_sample P fun q => Submodule.mem_pi.1 hy q trivial
  · intro x hx
    obtain ⟨y, rfl⟩ := descend_relation_surjective P x
    rw [Submodule.mem_comap, descend_relation_action, mem_shift_sample_iff hC] at hx
    exact descended_element_mem_shift_sample P hx

variable (P) in
def matrix_abs_value (ι : Type) : Set (Submodule R (ι → submodule_comparison P)) :=
  {S | ∃ A : ℕ → M.Sub ι, (Antitone fun q => (A q).1) ∧ shift_sample P A = S}

theorem exists_filtration_of_mem_image (hP : Antitone P) {S : Submodule R (ι → submodule_comparison P)} (h : S ∈ matrix_abs_value P ι) :
    ∃ A, PowerDominatingFiltration P A ∧ shift_sample P A = S := by
  obtain ⟨A, hA, rfl⟩ := h
  exact ⟨_, power_dominating_sup hP fun _ _ h => hA h, shift_sample_sup_power P A⟩

theorem restricted_submodule_family_axioms (hP : Antitone P) : SubmoduleFamilyAxioms R (submodule_comparison P) (matrix_abs_value P) where
  bot_mem ι _ := ⟨fun _ => ⊥, antitone_const, shift_sample_bot P⟩
  inf_mem hS hT := by
    obtain ⟨A, hA, rfl⟩ := exists_filtration_of_mem_image hP hS
    obtain ⟨B, hB, rfl⟩ := exists_filtration_of_mem_image hP hT
    exact ⟨_, fun _ _ h => (hA.log_quadratic_bound hB).anti h, shift_sample_inf hA hB⟩
  sup_mem := by
    rintro ι _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨_, fun _ _ h => sup_le_sup (hA h) (hB h), shift_sample_sup P A B⟩
  map_mem := by
    rintro ι κ _ _ t _ ⟨A, hA, rfl⟩
    exact ⟨_, fun _ _ h => Sub.map_monomial_1 t (hA h), shift_sample_map P t A⟩
  mem_comap_of_mem_fixed t _ hS := by
    obtain ⟨C, hC, rfl⟩ := exists_filtration_of_mem_image hP hS
    exact ⟨_, fun _ _ h => (hC.exi_108 t).anti h, shift_sample_comap t hC⟩

abbrev exists_bounded_rational_witness (hP : Antitone P) : int_102.{u} R := int_102.reindex_bounded_family (submodule_comparison P) (matrix_abs_value P) (restricted_submodule_family_axioms hP)

variable (hP : Antitone P)

def mk (A : ℕ → M.Sub ι) (hA : Antitone A) : (exists_bounded_rational_witness hP).Sub ι := ⟨shift_sample P A, A, hA, rfl⟩

def tow (S : (exists_bounded_rational_witness hP).Sub ι) : ℕ → M.Sub ι := (exists_filtration_of_mem_image hP S.2).choose

theorem tower_matrix_structure (S : (exists_bounded_rational_witness hP).Sub ι) : PowerDominatingFiltration P (tow hP S) := (exists_filtration_of_mem_image hP S.2).choose_spec.1
theorem shift_sample_recovers_subobject (S : (exists_bounded_rational_witness hP).Sub ι) : shift_sample P (tow hP S) = S.1 := (exists_filtration_of_mem_image hP S.2).choose_spec.2
theorem tower_of_shift_sample {S : (exists_bounded_rational_witness hP).Sub ι} (h : shift_sample P A = S.1) (q : ℕ) : tow hP S q = A q ⊔ (P q).pow ι := by
  have hT := tower_matrix_structure hP S
  exact le_antisymm ((shift_sample_le_iff_1 P).1 ((shift_sample_recovers_subobject hP S).trans h.symm).le q)
    (sup_le ((shift_sample_le_iff hT).1 (h.trans (shift_sample_recovers_subobject hP S).symm).le q) (hT.ge q))
theorem tow_mono {S T : (exists_bounded_rational_witness hP).Sub ι} (h : S ≤ T) (q : ℕ) : tow hP S q ≤ tow hP T q := by
  exact (shift_sample_le_iff (tower_matrix_structure hP T)).1 (by rwa [shift_sample_recovers_subobject, shift_sample_recovers_subobject]) q
private theorem tower_eq_of_shift_sample (hA : PowerDominatingFiltration P A) {S : (exists_bounded_rational_witness hP).Sub ι} (h : shift_sample P A = S.1) (q : ℕ) : tow hP S q = A q :=
  (tower_of_shift_sample hP h q).trans (hA.sup_pow_eq_pow_sup q)
theorem tower_inf (S T : (exists_bounded_rational_witness hP).Sub ι) (q : ℕ) : tow hP (S ⊓ T) q = tow hP S q ⊓ tow hP T q :=
  tower_eq_of_shift_sample hP ((tower_matrix_structure hP S).log_quadratic_bound (tower_matrix_structure hP T))
    (by rw [shift_sample_inf (tower_matrix_structure hP S) (tower_matrix_structure hP T), shift_sample_recovers_subobject, shift_sample_recovers_subobject]; rfl) q
theorem tower_matrix_preimage (t : Matrix κ ι R) (T : (exists_bounded_rational_witness hP).Sub κ) (q : ℕ) :
    tow hP (T.exi_108 t) q = (tow hP T q).exi_108 t :=
  tower_eq_of_shift_sample hP ((tower_matrix_structure hP T).exi_108 t) (by rw [shift_sample_comap t (tower_matrix_structure hP T), shift_sample_recovers_subobject]; rfl) q
theorem tower_map_sup (t : Matrix κ ι R) (S : (exists_bounded_rational_witness hP).Sub ι) (T : (exists_bounded_rational_witness hP).Sub κ) (q : ℕ) :
    tow hP (S.map t ⊔ T) q = (tow hP S q).map t ⊔ tow hP T q := by
  rw [tower_of_shift_sample hP (A := fun q => (tow hP S q).map t ⊔ tow hP T q)
    (by rw [shift_sample_sup, shift_sample_map, shift_sample_recovers_subobject, shift_sample_recovers_subobject]; rfl) q,
    sup_assoc, (tower_matrix_structure hP T).sup_pow_eq_pow_sup]

end Ari_102.weighted_tuple_condition
