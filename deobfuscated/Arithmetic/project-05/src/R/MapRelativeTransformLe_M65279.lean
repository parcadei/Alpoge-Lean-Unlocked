import Mathlib
import R.IterateIdealSucc_M70167
import R.LeIdealTransform_M25312
import R.DescendedDerivationApply_M94883

namespace SchemeGeometry_7

variable (k : Type*) [CommRing k] {S T : Type*} [CommRing S] [CommRing T]
  [Algebra k S] [Algebra k T]

theorem map_relative_transform_le (f : S →ₐ[k] T)
    (hf : Function.Surjective f) (J : Ideal S) :
    Ideal.map f.toRingHom (ideal_transform k (RingHom.ker f.toRingHom) J)
      ≤ relative_ideal_transform_1 k (Ideal.map f.toRingHom J) := by
  rw [Ideal.map_le_iff_le_comap, ideal_transform_le_iff]
  constructor
  · intro x hx
    rw [Ideal.mem_comap]
    exact ideal_le_enlargement k (Ideal.map f.toRingHom J) (Ideal.mem_map_of_mem f.toRingHom hx)
  · intro D hD x hx
    have hD' : ∀ s ∈ RingHom.ker f.toRingHom, D s ∈ RingHom.ker f.toRingHom :=
      (mem_log_derivations_iff k (RingHom.ker f.toRingHom) D).mp hD
    have hmem : f x ∈ Ideal.map f.toRingHom J := Ideal.mem_map_of_mem f.toRingHom hx
    have h2 := derivation_mem_differential_ideal_1 k (Ideal.map f.toRingHom J)
      (descend_derivation_1 f hf D hD') hmem
    rw [descended_derivation_apply] at h2
    rw [Ideal.mem_comap]
    exact h2

theorem map_iterated_kernel_transform_le (f : S →ₐ[k] T)
    (hf : Function.Surjective f) (r : ℕ) (J : Ideal S) :
    Ideal.map f.toRingHom (iterate_ideal_transform k (RingHom.ker f.toRingHom) r J)
      ≤ iterate_ideal_operation k r (Ideal.map f.toRingHom J) := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
      rw [iterate_ideal_transform_succ, iterate_ideal_succ]
      exact (map_relative_transform_le k f hf _).trans (relative_ideal_transform_monotone k ih)

theorem map_ideal_transform_le_relative_transform (f : S →ₐ[k] T)
    (hf : Function.Surjective f) {P : Ideal S} (hP : P = RingHom.ker f.toRingHom)
    (J : Ideal S) :
    Ideal.map f.toRingHom (ideal_transform k P J) ≤ relative_ideal_transform_1 k (Ideal.map f.toRingHom J) := by
  subst hP
  exact map_relative_transform_le k f hf J

theorem map_iterated_transform_le_of_eq_kernel (f : S →ₐ[k] T)
    (hf : Function.Surjective f) {P : Ideal S} (hP : P = RingHom.ker f.toRingHom)
    (r : ℕ) (J : Ideal S) :
    Ideal.map f.toRingHom (iterate_ideal_transform k P r J)
      ≤ iterate_ideal_operation k r (Ideal.map f.toRingHom J) := by
  subst hP
  exact map_iterated_kernel_transform_le k f hf r J

end SchemeGeometry_7
