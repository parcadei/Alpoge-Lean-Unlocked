module
public import P.TracePairingLieCriterion_M64678

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace com_125.Field
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem projector_admissible (x : h.W.M.F) : admissible_point (exi_148 x) :=
  (closed_cone_projection_spec (isc_100 (X := h.W.M.F)).1 (isc_100 (X := h.W.M.F)).2 x).1

theorem bilinear_form_projector (x p : h.W.M.F) (hp : admissible_point p) : matrix_family_bilinear_form x p = matrix_family_bilinear_form (exi_148 x) p := by
  obtain ⟨p', hp', -, hsum⟩ := h.trace_pairing_lie_criterion p hp
  have hc := closed_cone_projection_spec (isc_100 (X := h.W.M.F)).1 (isc_100 (X := h.W.M.F)).2 x
  have h1 : matrix_family_bilinear_form x p ≤ matrix_family_bilinear_form (exi_148 x) p := hc.2.2.1 p hp
  have h2 : matrix_family_bilinear_form x p' ≤ matrix_family_bilinear_form (exi_148 x) p' := hc.2.2.1 p' hp'
  have h3 := hsum x
  have h4 := hsum (exi_148 x)
  linarith

theorem mem_polar_cone_iff_pairing_eq_zero (x : h.W.M.F) : mem_polar_cone_1 x ↔ ∀ p : h.W.M.F, admissible_point p → matrix_family_bilinear_form x p = 0 := by
  constructor
  · intro hx p hp
    obtain ⟨p', hp', -, hsum⟩ := h.trace_pairing_lie_criterion p hp
    have h1 := hx p hp
    have h2 := hx p' hp'
    have h3 := hsum x
    linarith
  · intro hx p hp
    exact (hx p hp).le

theorem polar_cone_smul_add : IsClosed {x : h.W.M.F | mem_polar_cone_1 x} ∧ (∀ x y : h.W.M.F, mem_polar_cone_1 x → mem_polar_cone_1 y → mem_polar_cone_1 (x ⊞₂ y)) ∧
    ∀ (c : ℝ≥0) (x : h.W.M.F), mem_polar_cone_1 x → mem_polar_cone_1 (c • x) := by
  refine ⟨is_closed_polar_cone, fun x y hx hy => ?_, fun c x hx => hx.smul c⟩
  intro p hp
  rw [(h.admissible_translation_isometry p hp x y).1]
  have h1 := hx p hp
  have h2 := hy p hp
  linarith

theorem projector_eq_of_pairings (z q : h.W.M.F) (hq : admissible_point q) (e : ∀ u : h.W.M.F, admissible_point u → matrix_family_bilinear_form z u = matrix_family_bilinear_form q u) :
    exi_148 z = q := by
  have h1 : exi_148 z = exi_148 q := projection_eq_of_pairings_eq (isc_100 (X := h.W.M.F)).1 (isc_100 (X := h.W.M.F)).2 e
  rw [h1]
  exact Had_100.pro_108 ((isc_100 (X := h.W.M.F)).1.clo_100 (isc_100 (X := h.W.M.F)).2) hq

theorem kernel_projector_properties (x y : h.W.M.F) (c : ℝ≥0) (g : configuration_permutation_subgroup prime_measure_index) :
    admissible_point (exi_148 x) ∧ exi_148 (x ⊞₂ y) = exi_148 x ⊞₂ exi_148 y ∧ exi_148 (c • x) = c • exi_148 x ∧ exi_148 (g • x) = exi_148 x := by
  refine ⟨h.projector_admissible x, ?_, ?_, (kernel_projector_smul g x).1⟩
  · apply h.projector_eq_of_pairings
    · exact (isc_100 (X := h.W.M.F)).1.box _ (h.projector_admissible x) _ (h.projector_admissible y)
    · intro u hu
      rw [(h.admissible_translation_isometry u hu x y).1, (h.admissible_translation_isometry u hu (exi_148 x) (exi_148 y)).1, ← h.bilinear_form_projector x u hu,
        ← h.bilinear_form_projector y u hu]
  · apply h.projector_eq_of_pairings
    · exact (isc_100 (X := h.W.M.F)).1.smul c _ (h.projector_admissible x)
    · intro u hu
      rw [bilinear_form_smul_left, bilinear_form_smul_left, ← h.bilinear_form_projector x u hu]

def exists_nonzero_twisted_power_sum (x : h.W.M.F) : h.W.M.F := x ⊞₂ (h.trace_pairing_lie_criterion (exi_148 x) (h.kernel_projector_properties x x 0 1).1).choose

theorem exists_orthogonal_translation (x : h.W.M.F) : ∃ p' : h.W.M.F, admissible_point p' ∧ exi_148 x ⊞₂ p' = 0 ∧
    (∀ y : h.W.M.F, matrix_family_bilinear_form y (exi_148 x) + matrix_family_bilinear_form y p' = 0) ∧ h.exists_nonzero_twisted_power_sum x = x ⊞₂ p' := by
  obtain ⟨a, b, c⟩ := (h.trace_pairing_lie_criterion (exi_148 x) (h.kernel_projector_properties x x 0 1).1).choose_spec
  exact ⟨_, a, b, c, rfl⟩

theorem trace_witness_eq {a b : h.W.M.F} (ha : admissible_point a) (hb : admissible_point b) (e : a = b) :
    (h.trace_pairing_lie_criterion a ha).choose = (h.trace_pairing_lie_criterion b hb).choose := by
  subst e
  rfl

theorem pairing_orthogonal_add (q : h.W.M.F) (hq : admissible_point q) (z n : h.W.M.F) :
    matrix_family_bilinear_form z (n ⊞₂ q) = matrix_family_bilinear_form z n + matrix_family_bilinear_form z q := by
  obtain ⟨q', -, h_loc_8599, hsum⟩ := h.trace_pairing_lie_criterion q hq
  have h_loc_339 : q ⊞₂ q' = 0 := h_loc_8599
  exact HomogeneousEliminationData.pairing_box_add_of_opposite h_loc_339 (hsum n) (hsum z)

theorem bilinear_form_add_orthogonal (n n' q q' : h.W.M.F) (hn : mem_polar_cone_1 n) (hn' : mem_polar_cone_1 n') (hq : admissible_point q) (hq' : admissible_point q') :
    matrix_family_bilinear_form (n ⊞₂ q) (n' ⊞₂ q') = matrix_family_bilinear_form n n' + matrix_family_bilinear_form q q' := by
  rw [h.pairing_orthogonal_add q' hq', (h.admissible_translation_isometry q' hq' n q).1, (h.mem_polar_cone_iff_pairing_eq_zero n).1 hn q' hq', matrix_family_pairing_comm (n ⊞₂ q) n',
    h.pairing_orthogonal_add q hq, (h.mem_polar_cone_iff_pairing_eq_zero n').1 hn' q hq, matrix_family_pairing_comm n' n]
  ring

theorem dist_sq_orthogonal_add (n n' q q' : h.W.M.F) (hn : mem_polar_cone_1 n) (hn' : mem_polar_cone_1 n') (hq : admissible_point q) (hq' : admissible_point q') :
    dist (n ⊞₂ q) (n' ⊞₂ q') ^ 2 = dist n n' ^ 2 + dist q q' ^ 2 := by
  have e1 := dist_sq_eq_symm_integral (n ⊞₂ q) (n' ⊞₂ q')
  have e2 := dist_sq_eq_symm_integral n n'
  have spe_100 := dist_sq_eq_symm_integral q q'
  have s1 := h.bilinear_form_add_orthogonal n n' q q' hn hn' hq hq'
  have s2 := h.bilinear_form_add_orthogonal n n q q hn hn hq hq
  have mul_vec_eq_zero_of_det_ne_zero := h.bilinear_form_add_orthogonal n' n' q' q' hn' hn' hq' hq'
  rw [pairing_self_eq_norm_sq, pairing_self_eq_norm_sq, pairing_self_eq_norm_sq] at s2 mul_vec_eq_zero_of_det_ne_zero
  linarith

theorem dist_add_eq_local_norm (n q : h.W.M.F) (hn : mem_polar_cone_1 n) (hq : admissible_point q) : dist n (n ⊞₂ q) = isi_100 q := by
  have e := h.dist_sq_orthogonal_add n n 0 q hn hn (isc_100 (X := h.W.M.F)).1.zero hq
  rw [box_zero_eq_top, dist_self] at e
  have tan_101 : 0 ≤ isi_100 q := dist_nonneg
  have e' : dist n (n ⊞₂ q) ^ 2 = isi_100 q ^ 2 := by
    rw [e, dist_comm]
    show (0 : ℝ) ^ 2 + dist q 0 ^ 2 = dist q 0 ^ 2
    ring
  nlinarith [dist_nonneg (x := n) (y := n ⊞₂ q)]

theorem polar_projection_spec (x : h.W.M.F) : mem_polar_cone_1 (h.exists_nonzero_twisted_power_sum x) ∧ x = h.exists_nonzero_twisted_power_sum x ⊞₂ exi_148 x ∧ dist (h.exists_nonzero_twisted_power_sum x) x = isi_100 (exi_148 x) := by
  obtain ⟨p', hp', h_loc_8599, hsum, hrc⟩ := h.exists_orthogonal_translation x
  have hn : mem_polar_cone_1 (h.exists_nonzero_twisted_power_sum x) := by
    intro p hp
    have e : matrix_family_bilinear_form (h.exists_nonzero_twisted_power_sum x) p = 0 := by
      rw [hrc, (h.admissible_translation_isometry p hp x p').1, h.bilinear_form_projector x p hp, ← (h.admissible_translation_isometry p hp (exi_148 x) p').1, h_loc_8599,
        bilinear_form_zero_left]
    exact e.le
  have hx : x = h.exists_nonzero_twisted_power_sum x ⊞₂ exi_148 x := by
    have pri_108 : p' ⊞₂ exi_148 x = 0 := by rw [binary_sum_comm]; exact h_loc_8599
    have to_homogeneous_elimination_data : HomogeneousEliminationData p' (exi_148 x) x := by
      show matrix_family_bilinear_form x p' + matrix_family_bilinear_form x (exi_148 x) = 0
      rw [add_comm]
      exact hsum x
    rw [hrc]
    exact (HomogeneousEliminationData.presentation_support_restriction pri_108 to_homogeneous_elimination_data).symm
  refine ⟨hn, hx, ?_⟩
  have e := h.dist_add_eq_local_norm (h.exists_nonzero_twisted_power_sum x) (exi_148 x) hn (h.projector_admissible x)
  rw [← hx] at e
  exact e

theorem bounded_parameter_image (x : h.W.M.F) (I : Finset prime_measure_index) {Γ : Type} (Z : characteristic_locus → Γ) :
    (supported_on_variables I x → supported_on_variables I (h.exists_nonzero_twisted_power_sum x)) ∧ (bou_100 Z x → bou_100 Z (h.exists_nonzero_twisted_power_sum x)) := by
  obtain ⟨p', hp', -, -, hrc⟩ := h.exists_orthogonal_translation x
  constructor
  · intro hl g I' hg hd
    rw [hrc, smul_box_add, hl g I' hg hd, hp' g]
  · intro hf g hg
    rw [hrc, smul_box_add, hf g hg, hp' g]

theorem twisted_sum_real_smul (g : configuration_permutation_subgroup prime_measure_index) (x : h.W.M.F) : h.exists_nonzero_twisted_power_sum (g • x) = g • h.exists_nonzero_twisted_power_sum x := by
  have hc := h.trace_witness_eq (h.kernel_projector_properties (g • x) (g • x) 0 1).1 (h.kernel_projector_properties x x 0 1).1 (kernel_projector_smul g x).1
  have hinv : admissible_point (h.trace_pairing_lie_criterion (exi_148 x) (h.kernel_projector_properties x x 0 1).1).choose :=
    (h.trace_pairing_lie_criterion (exi_148 x) (h.kernel_projector_properties x x 0 1).1).choose_spec.1
  show g • x ⊞₂ (h.trace_pairing_lie_criterion (exi_148 (g • x)) (h.kernel_projector_properties (g • x) (g • x) 0 1).1).choose =
    g • (x ⊞₂ (h.trace_pairing_lie_criterion (exi_148 x) (h.kernel_projector_properties x x 0 1).1).choose)
  rw [hc, smul_box_add, hinv g]

theorem polar_projection_dist_le (x y : h.W.M.F) : dist (h.exists_nonzero_twisted_power_sum x) (h.exists_nonzero_twisted_power_sum y) ≤ dist x y := by
  obtain ⟨hnx, hx, -⟩ := h.polar_projection_spec x
  obtain ⟨hny, hy, -⟩ := h.polar_projection_spec y
  have e := h.dist_sq_orthogonal_add (h.exists_nonzero_twisted_power_sum x) (h.exists_nonzero_twisted_power_sum y) (exi_148 x) (exi_148 y) hnx hny (h.projector_admissible x)
    (h.projector_admissible y)
  rw [← hx, ← hy] at e
  nlinarith [dist_nonneg (x := h.exists_nonzero_twisted_power_sum x) (y := h.exists_nonzero_twisted_power_sum y), dist_nonneg (x := x) (y := y),
    sq_nonneg (dist (exi_148 x) (exi_148 y))]

theorem polar_projection_eq_self (x : h.W.M.F) (hx : mem_polar_cone_1 x) : h.exists_nonzero_twisted_power_sum x = x := by
  have h0 : exi_148 x = 0 := (Ari_102.PrimeLocalAnalysis.mem_polar_cone_iff_pairing_eq_zero x).1 hx
  have e := (h.polar_projection_spec x).2.1
  rw [h0, box_zero_eq_top] at e
  exact e.symm

end Ext

end com_125.Field
