import P.ReducePrimePowMul_M69557

noncomputable section
namespace w_arith.UniformTestBounds.AdjoinBasis
open TensorProduct

variable {K L : Type} [Field K] [Field L] [Algebra K L]

abbrev subring_algebra (R : Subring K) : Algebra R L := ((algebraMap K L).comp R.subtype).toAlgebra

section
variable (R R' : Subring K) [Algebra R R'] (hR : ∀ a : R, (algebraMap R R' a : K) = a)
include hR

theorem base_ring_le_extension : R ≤ R' := fun a ha => by
  have := (algebraMap R R' ⟨a, ha⟩).2; rwa [hR] at this

def exists_bounded_conjugate_cocharacter (s : Set L) : R' ⊗[R] gen R s →+* L :=
  letI := subring_algebra (L := L) R
  (Algebra.TensorProduct.productMap
    (⟨(algebraMap K L).comp R'.subtype, fun a => by
      show algebraMap K L (algebraMap R R' a : K) = algebraMap K L a; rw [hR]⟩ : R' →ₐ[R] L)
    (⟨(gen R s).subtype, fun _ => rfl⟩ : gen R s →ₐ[R] L)).toRingHom

theorem scalar_extension_tmul (s : Set L) (a : R') (y : gen R s) : exists_bounded_conjugate_cocharacter R R' hR s (a ⊗ₜ y) = algebraMap K L a * y := rfl

def point_set_degree_condition (s : Set L) : Prop := Function.Injective (exists_bounded_conjugate_cocharacter R R' hR s)

theorem map_cocharacter_mem_matrix (s : Set L) (x : R' ⊗[R] gen R s) : exists_bounded_conjugate_cocharacter R R' hR s x ∈ gen R' s := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a y =>
    rw [scalar_extension_tmul]
    exact Subring.mul_mem _ (algebra_map_mem_gen_1 a.2) (coordinate_condition_of_subfield_le (base_ring_le_extension R R' hR) le_rfl y.2)
  | add x y hx hy => rw [map_add]; exact Subring.add_mem _ hx hy

theorem dual_pairing_dimension_bound (s : Set L) {y : L} (hy : y ∈ gen R' s) : ∃ x, exists_bounded_conjugate_cocharacter R R' hR s x = y := by
  have : gen R' s ≤ (exists_bounded_conjugate_cocharacter R R' hR s).range := gen_mono_of_span_le.2 ⟨fun a ha => ⟨⟨a, ha⟩ ⊗ₜ 1, by simp [scalar_extension_tmul]⟩,
    fun x hx => ⟨1 ⊗ₜ ⟨x, coordinate_mem_generated_field hx⟩, by simp [scalar_extension_tmul]⟩⟩
  exact this hy

theorem exists_tensor_generated_ring_equiv (s : Set L) (h : point_set_degree_condition R R' hR s) :
    ∃ e : R' ⊗[R] gen R s ≃+* gen R' s, ∀ a y, (e (a ⊗ₜ y) : L) = algebraMap K L a * y := by
  let f : R' ⊗[R] gen R s →+* gen R' s := (exists_bounded_conjugate_cocharacter R R' hR s).codRestrict _ (map_cocharacter_mem_matrix R R' hR s)
  have bij : Function.Bijective f := ⟨fun x y e => h (congrArg Subtype.val e), fun y => by
    obtain ⟨x, hx⟩ := dual_pairing_dimension_bound R R' hR s y.2; exact ⟨x, Subtype.ext hx⟩⟩
  exact ⟨RingEquiv.ofBijective f bij, fun a y => rfl⟩

theorem point_degree_of_linear_independence (s : Set L) {ι : Type} (v : ι → L) (wed_100 : ∀ i, v i ∈ gen R s)
    (span : ∀ y ∈ gen R s, ∃ (F : Finset ι) (c : ι → R), y = ∑ i ∈ F, algebraMap K L (c i) * v i)
    (li : LinearIndependent K v) : point_set_degree_condition R R' hR s := by
  classical
  have rep : ∀ x : R' ⊗[R] gen R s, ∃ a : ι →₀ R', x = a.sum fun i r => r ⊗ₜ ⟨v i, wed_100 i⟩ := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul a y =>
      obtain ⟨F, c, hc⟩ := span y y.2
      refine ⟨∑ i ∈ F, Finsupp.single i (algebraMap R R' (c i) * a), ?_⟩
      rw [← Finsupp.sum_finsetSum_index (by simp) (by simp [TensorProduct.add_tmul])]
      simp only [Finsupp.sum_single_index, TensorProduct.zero_tmul]
      have : y = ∑ i ∈ F, c i • (⟨v i, wed_100 i⟩ : gen R s) := by
        apply Subtype.ext; rw [hc, AddSubmonoidClass.coe_finsetSum]; rfl
      rw [this, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, by rw [Finsupp.sum_add_index' (by simp) (by simp [TensorProduct.add_tmul])]⟩
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨a, rfl⟩ := rep x
  have h0 : a.mapRange (fun r : R' => (r : K)) (by simp) = 0 := by
    apply linearIndependent_iff.1 li
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
    rw [map_finsuppSum] at hx
    simpa [scalar_extension_tmul, Algebra.smul_def] using hx
  have : a = 0 := by
    ext i; have := congrArg (fun f => f i) h0; simpa using this
  simp [this]

end
end w_arith.UniformTestBounds.AdjoinBasis
