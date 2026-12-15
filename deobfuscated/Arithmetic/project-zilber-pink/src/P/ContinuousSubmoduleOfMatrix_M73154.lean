import Mathlib
import P.RootPairingTrichotomy_M88794

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelGeometry.holds_for_admissible_forms

variable {g : ℕ}

private def period_linear_map_2 (J : upper_half_plane_relation g ℝ) : upper_half_plane_relation g ℝ →ₗ[ℝ] upper_half_plane_relation g ℝ :=
  (1 / 2 : ℝ) • (LinearMap.id + LinearMap.mulLeft ℝ J ∘ₗ LinearMap.mulRight ℝ J)

private lemma projection_eq_half_add_conjugate (J a : upper_half_plane_relation g ℝ) :
    period_linear_map_2 J a = (1 / 2 : ℝ) • (a + J * a * J) := by
  simp [period_linear_map_2, mul_assoc]

private lemma upper_half_plane_map_mem {J : upper_half_plane_relation g ℝ} {L : Submodule ℝ (upper_half_plane_relation g ℝ)} (blo_104 : J * J = -1)
    (hN : RelatedMatrixImages J L) {a : upper_half_plane_relation g ℝ} (ha : a ∈ L) : period_linear_map_2 J a ∈ L := by
  have hc := hN _ (hN a ha)
  have h1 : J * J * a = -a := by rw [blo_104, neg_one_mul]
  have h2 : a * J * J = -a := by rw [mul_assoc, blo_104, mul_neg_one]
  have key : period_linear_map_2 J a = (-(1 / 4 : ℝ)) • (J * (J * a - a * J) - (J * a - a * J) * J) := by
    rw [projection_eq_half_add_conjugate]
    simp only [mul_sub, sub_mul, ← mul_assoc, h1, h2]
    module
  rw [key]
  exact L.smul_mem _ hc

private lemma projection_mem_pp {J : upper_half_plane_relation g ℝ} (blo_104 : J * J = -1) (a : upper_half_plane_relation g ℝ) :
    period_linear_map_2 J a ∈ pp J := by
  have h3 : J * a * J * J = -(J * a) := by rw [mul_assoc, blo_104, mul_neg_one]
  have h4 : J * (J * a * J) = -(a * J) := by
    rw [← mul_assoc, ← mul_assoc, blo_104, neg_one_mul, neg_mul]
  simp only [pp, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, projection_eq_half_add_conjugate, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add,
    h3, h4]
  module

private lemma projection_eq_self_of_mem_pp {J a : upper_half_plane_relation g ℝ} (blo_104 : J * J = -1) (ha : a ∈ pp J) :
    period_linear_map_2 J a = a := by
  have ha' : a * J + J * a = 0 := by simpa [pp] using ha
  have h : J * a * J = a := by
    rw [mul_assoc, eq_neg_of_add_eq_zero_left ha', mul_neg, ← mul_assoc, blo_104, neg_one_mul, neg_neg]
  rw [projection_eq_half_add_conjugate, h]
  module

private lemma finrank_inf_eq_trace_projection {J : upper_half_plane_relation g ℝ} {L : Submodule ℝ (upper_half_plane_relation g ℝ)} (blo_104 : J * J = -1)
    (hN : RelatedMatrixImages J L) :
    (Module.finrank ℝ ↥(L ⊓ pp J) : ℝ) =
      LinearMap.trace ℝ L ((period_linear_map_2 J).restrict fun _ ha => upper_half_plane_map_mem blo_104 hN ha) := by
  have hp : LinearMap.IsProj ((L ⊓ pp J).comap L.subtype)
      ((period_linear_map_2 J).restrict fun _ ha => upper_half_plane_map_mem blo_104 hN ha) :=
    { map_mem := fun x => ⟨upper_half_plane_map_mem blo_104 hN x.2, projection_mem_pp blo_104 x⟩
      map_id := fun x hx => Subtype.ext (projection_eq_self_of_mem_pp blo_104 hx.2) }
  rw [hp.trace, (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq]

private lemma trace_restrict_eq_coord_sum {J : upper_half_plane_relation g ℝ} {L : Submodule ℝ (upper_half_plane_relation g ℝ)} (π : upper_half_plane_relation g ℝ →ₗ[ℝ] L)
    (hπ : ∀ a : L, π a = a) (hL : ∀ a ∈ L, period_linear_map_2 J a ∈ L) :
    LinearMap.trace ℝ L ((period_linear_map_2 J).restrict hL) =
      ∑ i, (Module.finBasis ℝ L).coord i (π (period_linear_map_2 J (Module.finBasis ℝ L i))) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Module.finBasis ℝ L), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.coord_apply, ← hπ ((period_linear_map_2 J).restrict hL _)]
  rfl

theorem continuous_submodule_of_matrix : intersection_finrank_constant := by
  intro g X _ s J L hs h_mem_999 blo_104 x hx y hy
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl L
  let π := Submodule.projectionOnto L q hq
  have hπ : ∀ a : L, π a = a := fun a => Submodule.projectionOnto_apply_left hq a
  let b := Module.finBasis ℝ L
  let f : X → ℝ := fun z => ∑ i, ((b.coord i).comp π) (period_linear_map_2 (J z) (b i))
  have hf : ContinuousOn f s := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    refine (LinearMap.continuous_of_finiteDimensional ((b.coord i).comp π)).comp_continuousOn ?_
    simp only [projection_eq_half_add_conjugate]
    exact ((continuous_const.add ((continuous_id.matrix_mul continuous_const).matrix_mul
      continuous_id)).const_smul (1 / 2 : ℝ)).comp_continuousOn h_mem_999
  have key : ∀ z ∈ s, (Module.finrank ℝ ↥(L ⊓ pp (J z)) : ℝ) = f z := fun z hz => by
    rw [finrank_inf_eq_trace_projection (blo_104 z hz).1 (blo_104 z hz).2, trace_restrict_eq_coord_sum π hπ]
    rfl
  have hc : ContinuousOn (fun z => Module.finrank ℝ ↥(L ⊓ pp (J z))) s := by
    rw [Nat.isClosedEmbedding_coe_real.isInducing.continuousOn_iff]
    exact hf.congr fun z hz => key z hz
  exact hs.constant hc hx hy

end SiegelGeometry.holds_for_admissible_forms
