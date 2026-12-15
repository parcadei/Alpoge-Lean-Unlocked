import P.Bounded_M98742
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces.is_local_equation_pair

open IntermediateFieldIndependence_2
open scoped Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
  {ι : Type} [Fintype ι]

variable (Ω) in
def exists_simultaneous_valuation_witness (s : ι → F) (l : ι → L) : F := ∑ i, algebraic_relation_of_cofinite_specializations Ω (l i) * s i

lemma weierstrass_operator_add (s : ι → F) (l l' : ι → L) : exists_simultaneous_valuation_witness Ω s (l + l') = exists_simultaneous_valuation_witness Ω s l + exists_simultaneous_valuation_witness Ω s l' := by
  simp [exists_simultaneous_valuation_witness, algebraic_relation_of_cofinite_specializations, add_mul, Finset.sum_add_distrib]

lemma valuation_witness_smul (s : ι → F) (c : L) (l : ι → L) : exists_simultaneous_valuation_witness Ω s (c • l) = algebraic_relation_of_cofinite_specializations Ω c * exists_simultaneous_valuation_witness Ω s l := by
  simp [exists_simultaneous_valuation_witness, algebraic_relation_of_cofinite_specializations, Finset.mul_sum, mul_assoc]

lemma eval_single_eq_coordinate (s : ι → F) (j : ι) : exists_simultaneous_valuation_witness Ω s (Pi.single j (1 : L)) = s j := by
  simp [exists_simultaneous_valuation_witness, algebraic_relation_of_cofinite_specializations, Pi.single_apply]

variable (L Ω) in
def relation_solution_submodule (s : ι → F) (P : F → Prop) (h0 : P 0) (log_height_add_le_of_finrank_le : ∀ a b, P a → P b → P (a + b))
    (aeval_smul_of_homogeneous_2 : ∀ (c : L) a, P a → P (algebraic_relation_of_cofinite_specializations Ω c * a)) : Submodule L (ι → L) where
  carrier := {l | P (exists_simultaneous_valuation_witness Ω s l)}
  zero_mem' := by simpa [exists_simultaneous_valuation_witness, algebraic_relation_of_cofinite_specializations] using h0
  add_mem' := fun {a b} ha hb => by
    show P (exists_simultaneous_valuation_witness Ω s (a + b))
    rw [weierstrass_operator_add]
    exact log_height_add_le_of_finrank_le _ _ ha hb
  smul_mem' := fun c l hl => by
    show P (exists_simultaneous_valuation_witness Ω s (c • l))
    rw [valuation_witness_smul]
    exact aeval_smul_of_homogeneous_2 c _ hl

lemma eventually_not_of_exceptional (s : ι → F) (P : F → Prop) (h0 : P 0) (log_height_add_le_of_finrank_le : ∀ a b, P a → P b → P (a + b))
    (aeval_smul_of_homogeneous_2 : ∀ (c : L) a, P a → P (algebraic_relation_of_cofinite_specializations Ω c * a)) (v : ι → L) (wed_100 : ¬ P (exists_simultaneous_valuation_witness Ω s v)) :
    hol_101 L Ω s fun q => ¬ P q := by
  obtain ⟨f, hfv, hle⟩ :=
    Submodule.exists_le_ker_of_notMem (p := relation_solution_submodule L Ω s P h0 log_height_add_le_of_finrank_le aeval_smul_of_homogeneous_2) (v := v) wed_100
  set z : ι → L := fun i => f fun j => if i = j then 1 else 0
  have hf : ∀ l, f l = l ⬝ᵥ z := fun l => by
    rw [LinearMap.pi_apply_eq_sum_univ f l]
    simp [dotProduct, z]
  refine ⟨{z}, fun h => hfv ?_, fun l hl hP => hl z (Finset.mem_singleton_self z) ?_⟩
  · rw [hf, ← Finset.mem_singleton.mp h, dotProduct_zero]
  · rw [← hf]
    exact LinearMap.mem_ker.mp (hle (show l ∈ relation_solution_submodule L Ω s P h0 log_height_add_le_of_finrank_le aeval_smul_of_homogeneous_2 from hP))

variable (L) in
lemma holds_outside_small_exception_of_forall (s : ι → F) (p : F → Prop) (h : ∀ l : ι → L, p (exists_simultaneous_valuation_witness Ω s l)) : hol_101 L Ω s p :=
  ⟨∅, by simp, fun l _ => h l⟩

lemma outside_small_exception_and {s : ι → F} {p p' : F → Prop} (h : hol_101 L Ω s p) (h' : hol_101 L Ω s p') :
    hol_101 L Ω s fun q => p q ∧ p' q := by
  obtain ⟨Z, int_109, hp⟩ := h
  obtain ⟨Z', hZ', hp'⟩ := h'
  refine ⟨Z ∪ Z', by simp [int_109, hZ'], fun l hl => ⟨hp l fun z hz => hl z ?_, hp' l fun z hz => hl z ?_⟩⟩
  · exact Finset.mem_union_left _ hz
  · exact Finset.mem_union_right _ hz

lemma holds_outside_small_exception_mono {s : ι → F} {p p' : F → Prop} (h : hol_101 L Ω s p) (hp : ∀ q, p q → p' q) :
    hol_101 L Ω s p' := by
  obtain ⟨Z, int_109, h⟩ := h
  exact ⟨Z, int_109, fun l hl => hp _ (h l hl)⟩

lemma holds_outside_small_exception_finset {α : Type} (s : ι → F) (𝒱 : Finset α) (p : α → F → Prop)
    (h : ∀ V ∈ 𝒱, hol_101 L Ω s (p V)) : hol_101 L Ω s fun q => ∀ V ∈ 𝒱, p V q := by
  induction 𝒱 using Finset.induction_on with
  | empty => exact holds_outside_small_exception_of_forall L s _ fun l V hV => absurd hV (Finset.notMem_empty V)
  | insert a S _ ih =>
    refine holds_outside_small_exception_mono (outside_small_exception_and (h a (Finset.mem_insert_self a S))
      (ih fun V hV => h V (Finset.mem_insert_of_mem hV))) fun q hq V hV => ?_
    rcases Finset.mem_insert.mp hV with rfl | hV
    · exact hq.1
    · exact hq.2 V hV

variable (L) in
def coordinate_vector_submodule (z : ι → L) : Submodule L (ι → L) where
  carrier := {l | l ⬝ᵥ z = 0}
  zero_mem' := by simp
  add_mem' := fun {a b} (ha : a ⬝ᵥ z = 0) (hb : b ⬝ᵥ z = 0) => by
    show (a + b) ⬝ᵥ z = 0
    rw [add_dotProduct, ha, hb, add_zero]
  smul_mem' := fun c l (hl : l ⬝ᵥ z = 0) => by
    show (c • l) ⬝ᵥ z = 0
    rw [smul_dotProduct, hl, smul_zero]

lemma exists_simultaneous_witness [Infinite L] (s : ι → F) (p : F → Prop) (h : hol_101 L Ω s p) :
    ∃ l : ι → L, p (exists_simultaneous_valuation_witness Ω s l) := by
  obtain ⟨Z, int_109, hp⟩ := h
  have htop : ⊤ ∉ Z.image (coordinate_vector_submodule L) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro z hz he
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (ne_of_mem_of_not_mem hz int_109)
    have hmem : Pi.single j (1 : L) ∈ coordinate_vector_submodule L z := he ▸ Submodule.mem_top
    exact hj (by simpa [coordinate_vector_submodule, single_dotProduct] using hmem)
  obtain ⟨l, hl⟩ := (Set.ne_univ_iff_exists_notMem _).mp
    (Subspace.biUnion_ne_univ_of_top_notMem htop)
  refine ⟨l, hp l fun z hz h0 => hl ?_⟩
  simp only [Set.mem_iUnion]
  exact ⟨coordinate_vector_submodule L z, Finset.mem_image_of_mem _ hz, h0⟩

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces.is_local_equation_pair

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open IntermediateFieldIndependence_2 is_local_equation_pair
open scoped Classical

theorem valuation_span_condition_holds : valuation_extension_condition_83 := by
  intro L Ω F _ _ _ _ _ _ ι _ s
  refine ⟨fun p hp => exists_simultaneous_witness s p hp, fun hs 𝒱 over_object => ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hs
  have eva_108 : hol_101 L Ω s fun q => q ≠ 0 :=
    eventually_not_of_exceptional (Ω := Ω) s (fun q => q = 0) rfl (fun a b ha hb => by rw [ha, hb, add_zero])
      (fun c a ha => by rw [ha, mul_zero]) (Pi.single j 1) (by rw [eval_single_eq_coordinate]; exact hj)
  refine holds_outside_small_exception_mono (outside_small_exception_and eva_108 (holds_outside_small_exception_finset s 𝒱 _ fun V hV => ?_)) fun q hq => hq
  set m := Finset.univ.sup fun i => V.valuation (s i) with hm
  have hc : ∀ c : L, V.valuation (algebraic_relation_of_cofinite_specializations Ω c : F) ≤ 1 := fun c =>
    (V.valuation_le_one_iff _).mpr (over_object V hV c)
  have hjm : V.valuation (s j) ≤ m := Finset.le_sup (f := fun i => V.valuation (s i))
    (Finset.mem_univ j)
  have hm0 : 0 < m := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hj)) hjm
  obtain ⟨i0, -, mul_vec_mem_kernel⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨j, Finset.mem_univ j⟩
    fun i => V.valuation (s i)
  have hlt : hol_101 L Ω s fun q => ¬ V.valuation q < m :=
    eventually_not_of_exceptional s (fun q => V.valuation q < m) (by simpa using hm0)
      (fun a b ha hb => Valuation.map_add_lt _ ha hb)
      (fun c a ha => by
        rw [Valuation.map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hc c)) ha)
      (Pi.single i0 1) (by rw [eval_single_eq_coordinate, ← mul_vec_mem_kernel]; exact lt_irrefl _)
  have hle : hol_101 L Ω s fun q => V.valuation q ≤ m :=
    holds_outside_small_exception_of_forall L s _ fun l => Valuation.map_sum_le _ fun i _ => by
      rw [Valuation.map_mul]
      exact (mul_le_of_le_one_left' (hc (l i))).trans
        (Finset.le_sup (f := fun i => V.valuation (s i)) (Finset.mem_univ i))
  exact holds_outside_small_exception_mono (outside_small_exception_and hle hlt) fun q hq => le_antisymm hq.1 (not_lt.mp hq.2)

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
