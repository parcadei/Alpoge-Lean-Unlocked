import Mathlib
import P.RootPairingTrichotomy_M88794

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelGeometry.holds_for_admissible_forms

variable {g : ℕ}

private lemma mem_pp_iff_anticommutes {J a : upper_half_plane_relation g ℝ} : a ∈ pp J ↔ a * J + J * a = 0 := by
  simp [pp]

private lemma commutator_jacobi_identity (x p q : upper_half_plane_relation g ℝ) :
    x * (p * q - q * p) - (p * q - q * p) * x =
      ((x * p - p * x) * q - q * (x * p - p * x)) + (p * (x * q - q * x) - (x * q - q * x) * p) := by
  noncomm_ring

private lemma commutator_mem_sup (P : Submodule ℝ (upper_half_plane_relation g ℝ)) (x : upper_half_plane_relation g ℝ)
    (h1 : ∀ p ∈ P, x * p - p * x ∈ P ⊔ exists_uniform_witnesses (P : Set (upper_half_plane_relation g ℝ)))
    (h2 : ∀ p ∈ P, ∀ q ∈ P, x * (p * q - q * p) - (p * q - q * p) * x ∈ P ⊔ exists_uniform_witnesses (P : Set (upper_half_plane_relation g ℝ))) :
    RelatedMatrixImages x (P ⊔ exists_uniform_witnesses (P : Set (upper_half_plane_relation g ℝ))) := by
  intro a ha
  let D : upper_half_plane_relation g ℝ →ₗ[ℝ] upper_half_plane_relation g ℝ := LinearMap.mulLeft ℝ x - LinearMap.mulRight ℝ x
  have hle : P ⊔ exists_uniform_witnesses (P : Set (upper_half_plane_relation g ℝ)) ≤ (P ⊔ exists_uniform_witnesses (P : Set (upper_half_plane_relation g ℝ))).comap D := by
    refine sup_le (fun p hp => by simpa [D] using h1 p hp) (Submodule.span_le.2 ?_)
    rintro _ ⟨p, hp, q, hq, rfl⟩
    simpa [D] using h2 p hp q hq
  simpa [D] using hle ha

private lemma commutator_mem_of_commute {J c p : upper_half_plane_relation g ℝ} (hc : J * c - c * J = 0) (hp : p ∈ pp J) :
    c * p - p * c ∈ pp J := by
  rw [mem_pp_iff_anticommutes] at hp ⊢
  have e : (c * p - p * c) * J + J * (c * p - p * c) =
      c * (p * J + J * p) - (p * J + J * p) * c + (J * c - c * J) * p + p * (J * c - c * J) := by
    noncomm_ring
  rw [e, hp, hc]
  simp

private lemma commutator_commutes_with_complex_structure {J d p : upper_half_plane_relation g ℝ} (hd : d ∈ pp J) (hp : p ∈ pp J) :
    J * (d * p - p * d) - (d * p - p * d) * J = 0 := by
  rw [mem_pp_iff_anticommutes] at hd hp
  have e : J * (d * p - p * d) - (d * p - p * d) * J =
      (d * J + J * d) * p - d * (p * J + J * p) - (p * J + J * p) * d + p * (d * J + J * d) := by
    noncomm_ring
  rw [e, hd, hp]
  simp

private lemma lie_intersection_bound {J c : upper_half_plane_relation g ℝ} {L : Submodule ℝ (upper_half_plane_relation g ℝ)}
    (hc : J * c - c * J = 0) (extension_size_le : ∀ p ∈ L ⊓ pp J, c * p - p * c ∈ L) :
    RelatedMatrixImages c ((L ⊓ pp J) ⊔ exists_uniform_witnesses ((L ⊓ pp J : Submodule ℝ _) : Set (upper_half_plane_relation g ℝ))) := by
  have hP : ∀ p ∈ L ⊓ pp J, c * p - p * c ∈ L ⊓ pp J := fun p hp =>
    ⟨extension_size_le p hp, commutator_mem_of_commute hc hp.2⟩
  refine commutator_mem_sup _ c (fun p hp => Submodule.mem_sup_left (hP p hp)) ?_
  intro p hp q hq
  rw [commutator_jacobi_identity]
  exact Submodule.mem_sup_right (add_mem (Submodule.subset_span ⟨_, hP p hp, q, hq, rfl⟩)
    (Submodule.subset_span ⟨p, hp, _, hP q hq, rfl⟩))

private lemma intersection_submodule_condition {J d : upper_half_plane_relation g ℝ} {L : Submodule ℝ (upper_half_plane_relation g ℝ)}
    (hL : ∀ a ∈ L, ∀ b ∈ L, a * b - b * a ∈ L) (hd : d ∈ L ⊓ pp J) :
    RelatedMatrixImages d ((L ⊓ pp J) ⊔ exists_uniform_witnesses ((L ⊓ pp J : Submodule ℝ _) : Set (upper_half_plane_relation g ℝ))) := by
  have hP : ∀ p ∈ L ⊓ pp J, ∀ q ∈ L ⊓ pp J,
      (d * p - p * d) * q - q * (d * p - p * d) ∈ L ⊓ pp J := fun p hp q hq =>
    ⟨hL _ (hL d hd.1 p hp.1) q hq.1, commutator_mem_of_commute (commutator_commutes_with_complex_structure hd.2 hp.2) hq.2⟩
  refine commutator_mem_sup _ d
    (fun p hp => Submodule.mem_sup_right (Submodule.subset_span ⟨d, hd, p, hp, rfl⟩)) ?_
  intro p hp q hq
  rw [commutator_jacobi_identity, ← neg_sub ((d * q - q * d) * p)]
  exact Submodule.mem_sup_left (sub_mem (hP p hp q hq) (hP q hq p hp))

theorem elliptic_differential_independence_1 : differential_independence_3 := by
  intro g J L blo_104 hL hN
  constructor
  · exact lie_intersection_bound (sub_self _) (fun p hp => hN p hp.1)
  · intro b hb
    have h1 : J * (J * b) = -b := by rw [← mul_assoc, blo_104, neg_one_mul]
    have h2 : b * J * J = -b := by rw [mul_assoc, blo_104, mul_neg_one]
    have h3 : J * b * J * J = -(J * b) := by rw [mul_assoc, blo_104, mul_neg_one]
    have h4 : J * (J * b * J) = -(b * J) := by
      rw [← mul_assoc, ← mul_assoc, blo_104, neg_one_mul, neg_mul]
    have hme_113 : b + J * b * J ∈ L := by
      have e : b + J * b * J = (-2⁻¹ : ℝ) • (J * (J * b - b * J) - (J * b - b * J) * J) := by
        rw [mul_sub, sub_mul, h1, h2, ← mul_assoc]
        module
      rw [e]
      exact L.smul_mem _ (hN _ (hN b hb))
    have h_mem_2474 : b + J * b * J ∈ L ⊓ pp J := by
      refine ⟨hme_113, mem_pp_iff_anticommutes.2 ?_⟩
      rw [add_mul, mul_add, h3, h4]
      abel
    have extension_size_le : b - J * b * J ∈ L := by
      have e : b - J * b * J = b + b - (b + J * b * J) := by abel
      rw [e]
      exact sub_mem (add_mem hb hb) hme_113
    have h_loc_7048 : J * (b - J * b * J) - (b - J * b * J) * J = 0 := by
      rw [mul_sub, sub_mul, h3, h4]
      abel
    have hc := lie_intersection_bound h_loc_7048 (fun p hp => hL _ extension_size_le p hp.1)
    have he := intersection_submodule_condition hL h_mem_2474
    intro a ha
    have e : b * a - a * b = (2⁻¹ : ℝ) • (((b - J * b * J) * a - a * (b - J * b * J)) +
        ((b + J * b * J) * a - a * (b + J * b * J))) := by
      simp only [sub_mul, add_mul, mul_sub, mul_add]
      module
    rw [e]
    exact Submodule.smul_mem _ _ (add_mem (hc a ha) (he a ha))

end SiegelGeometry.holds_for_admissible_forms
