module

public import P.LocalComponentLifting_M74226

@[expose] public section

open Filter
namespace Ari_102.PrimeLocalAnalysis.SymmetricPairing

section GaloisEquivariantPlaneData
variable {k V X : Type*} [Field k] [AddCommGroup V] [Module k V] {P : Submodule k V} {B : V → V → X}
  (symm : ∀ u v, B u v = B v u) (scale : ∀ (c : k) u v, c ≠ 0 → B (c • u) v = B u v)
  (finite_polynomial_system_estimate : ∀ u ∈ P, ∀ v ∈ P, LinearIndependent k ![u, v] → B (u + v) v = B u v)
include symm scale finite_polynomial_system_estimate

theorem pairing_shear_invariant {u v : V} (hu : u ∈ P) (wed_100 : v ∈ P) (h : LinearIndependent k ![u, v]) {a : k} (ha : a ≠ 0)
    (b : k) : B (a • u + b • v) v = B u v := by
  obtain rfl | hb := eq_or_ne b 0
  · rw [zero_smul, add_zero, scale a u v ha]
  have h' : LinearIndependent k ![a • u, b • v] := (LinearIndependent.pair_smul_smul_iff ha.isUnit hb.isUnit).2 h
  have := finite_polynomial_system_estimate _ (P.smul_mem a hu) _ (P.smul_mem b wed_100) h'
  rwa [symm _ (b • v), scale b v _ hb, symm _ (b • v), scale b v _ hb, symm v, symm v, scale a u v ha] at this

theorem invariant_basis_change {u v : V} (hu : u ∈ P) (wed_100 : v ∈ P) (h : LinearIndependent k ![u, v]) {a b c d : k}
    (ha : a ≠ 0) (det : a * d ≠ b * c) : B (a • u + b • v) (c • u + d • v) = B u v := by
  have h' : LinearIndependent k ![v, a • u + b • v] := by
    have := LinearIndependent.pair_add_smul_add_smul_iff (a := 0) (b := 1) (c := a) (d := b) |>.2
      ⟨h, by simpa using ha.symm⟩
    simpa using this
  have e : c • u + d • v = ((a * d - b * c) / a) • v + (c / a) • (a • u + b • v) := by
    match_scalars <;> (field_simp; try ring)
  rw [← pairing_shear_invariant symm scale finite_polynomial_system_estimate hu wed_100 h ha b, symm _ v, symm, e]
  exact pairing_shear_invariant symm scale finite_polynomial_system_estimate wed_100 (P.add_mem (P.smul_mem a hu) (P.smul_mem b wed_100)) h'
    (div_ne_zero (sub_ne_zero.2 det) ha) _

theorem common_measure_projective_identity {u v u' v' : V} (hu : u ∈ P) (wed_100 : v ∈ P) (h : LinearIndependent k ![u, v])
    (hs : Submodule.span k {u, v} = Submodule.span k {u', v'}) : B u v = B u' v' := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 (hs.ge (Submodule.subset_span (Set.mem_insert u' _)))
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 (hs.ge (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  obtain ⟨a', b', e₁⟩ := Submodule.mem_span_pair.1 (hs.le (Submodule.subset_span (Set.mem_insert u _)))
  obtain ⟨c', d', e₂⟩ := Submodule.mem_span_pair.1 (hs.le (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  obtain ⟨h₁, h₂⟩ := h.eq_of_pair (s := a' * a + b' * c) (t := a' * b + b' * d) (s' := 1) (t' := 0)
    (by rw [one_smul, zero_smul, add_zero]; refine Eq.trans ?_ e₁; module)
  obtain ⟨h₃, h₄⟩ := h.eq_of_pair (s := c' * a + d' * c) (t := c' * b + d' * d) (s' := 0) (t' := 1)
    (by rw [one_smul, zero_smul, zero_add]; refine Eq.trans ?_ e₂; module)
  have det : a * d ≠ b * c := fun e => one_ne_zero (α := k) (by
    linear_combination (a' * d' - b' * c') * e - (c' * b + d' * d) * h₁ - h₄ + (c' * a + d' * c) * h₂)
  obtain rfl | ha := eq_or_ne a 0
  · have hb : b ≠ 0 := fun e => det (by simp [e])
    rw [add_comm _ (b • v), add_comm _ (d • v), symm u v,
      invariant_basis_change symm scale finite_polynomial_system_estimate wed_100 hu (LinearIndependent.pair_symm_iff.1 h) hb det.symm]
  · rw [invariant_basis_change symm scale finite_polynomial_system_estimate hu wed_100 h ha det]
end GaloisEquivariantPlaneData

variable {p : ℕ} [Fact p.Prime] {u v : finite_coordinate_space p} {φ ψ : CommonFormallyEtaleHypersurfaceChart p}

structure DifferentialGeneratingSystem (u v : finite_coordinate_space p) (φ ψ : CommonFormallyEtaleHypersurfaceChart p) : Prop where
  integrable_point_shift_base : etale_chart_condition p φ
  integrable_base_shift_point : etale_chart_condition p ψ
  phi_apply_ne_zero : φ u ≠ 0
  psi_apply_ne_zero : ψ v ≠ 0
  eq₁ : φ v = 0
  eq₂ : ψ u = 0

theorem DifferentialGeneratingSystem.symm (h : DifferentialGeneratingSystem u v φ ψ) : DifferentialGeneratingSystem v u ψ φ := ⟨h.integrable_base_shift_point, h.integrable_point_shift_base, h.psi_apply_ne_zero, h.phi_apply_ne_zero, h.eq₂, h.eq₁⟩

theorem coordinate_functional_pairing {i j : ℕ} (h : i ≠ j) : DifferentialGeneratingSystem (e p i) (e p j) (indexed_coordinate_functional p i) (indexed_coordinate_functional p j) :=
  ⟨coordinate_functional_condition i, coordinate_functional_condition j, by simp, by simp, by simp [h], by simp [h.symm]⟩

theorem projective_pair_generates {s t : OnePoint (ZMod p)} (h : s ≠ t) : DifferentialGeneratingSystem (projective_line_vector_1 s) (projective_line_vector_1 t) (projective_functional t) (projective_functional s) :=
  ⟨projective_point_condition_2 t, projective_point_condition_2 s, mt projective_pairing_eq_zero_iff.1 h.symm, mt projective_pairing_eq_zero_iff.1 h, projective_pairing_eq_zero_iff.2 rfl,
    projective_pairing_eq_zero_iff.2 rfl⟩

theorem span_pair_add_smul {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (x y : V) (c : k) :
    Submodule.span k {x, y} = Submodule.span k {x + c • y, y} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;>
    rintro _ (rfl | rfl) <;> refine Submodule.mem_span_pair.2 ?_
  exacts [⟨1, -c, by module⟩, ⟨0, 1, by module⟩, ⟨1, c, by module⟩, ⟨0, 1, by module⟩]

theorem span_projective_line_vectors (c : ZMod p) :
    Submodule.span (ZMod p) {e p 0, e p 1} = Submodule.span (ZMod p) {projective_line_vector_1 c, projective_line_vector_1 OnePoint.infty} :=
  span_pair_add_smul _ _ c

theorem span_projective_functionals (c : ZMod p) :
    Submodule.span (ZMod p) {indexed_coordinate_functional p 0, indexed_coordinate_functional p 1} = Submodule.span (ZMod p) {projective_functional OnePoint.infty, projective_functional c} := by
  have e : projective_functional c = -(indexed_coordinate_functional p 1 + -c • indexed_coordinate_functional p 0) := by
    change c • indexed_coordinate_functional p 0 - indexed_coordinate_functional p 1 = _
    module
  rw [Set.pair_comm, span_pair_add_smul _ _ (-c), Set.pair_comm, e, Submodule.span_insert, Submodule.span_insert,
    ← Set.neg_singleton, Submodule.span_neg]
  rfl

theorem DifferentialGeneratingSystem.exists_chart_action_on_coordinates (h : DifferentialGeneratingSystem u v φ ψ) (h₁ : φ u = 1) (h₂ : ψ v = 1) : ∃ g : residue_linear_subgroup p, g.1 (e p 0) = u ∧
    g.1 (e p 1) = v ∧ chart_action_reindex g (indexed_coordinate_functional p 0) = φ ∧ chart_action_reindex g (indexed_coordinate_functional p 1) = ψ := by
  obtain ⟨g, hg⟩ := residue_linear_subgroup.linear_independent_of_local_matrix ![u, v] ![φ, ψ] (Fin.forall_fin_two.2 ⟨h.integrable_point_shift_base, h.integrable_base_shift_point⟩)
    (by simp [Fin.forall_fin_two, h₁, h₂, h.eq₁, h.eq₂])
  exact ⟨g, (hg 0).1, (hg 1).1, (hg 0).2, (hg 1).2⟩

theorem exists_dual_functionals (h : LinearIndependent (ZMod p) ![u, v]) : ∃ φ ψ, DifferentialGeneratingSystem u v φ ψ ∧ φ u = 1 ∧ ψ v = 1 := by
  obtain ⟨φ, fin, dual⟩ := exists_separating_linear_forms _ h
  have h₁ : φ 0 u = 1 := dual 0 0
  have h₂ : φ 1 v = 1 := dual 1 1
  exact ⟨φ 0, φ 1, ⟨fin 0, fin 1, h₁ ▸ one_ne_zero, h₂ ▸ one_ne_zero, dual 0 1, dual 1 0⟩, h₁, h₂⟩

theorem exists_dual_vectors (hφ : etale_chart_condition p φ) (hψ : etale_chart_condition p ψ) (h : LinearIndependent (ZMod p) ![φ, ψ]) :
    ∃ u v, DifferentialGeneratingSystem u v φ ψ ∧ φ u = 1 ∧ ψ v = 1 := by
  obtain ⟨v, dual⟩ := exists_dual_vectors_of_linear_independent _ h
  have h₁ : φ (v 0) = 1 := dual 0 0
  have h₂ : ψ (v 1) = 1 := dual 1 1
  exact ⟨v 0, v 1, ⟨hφ, hψ, h₁ ▸ one_ne_zero, h₂ ▸ one_ne_zero, dual 0 1, dual 1 0⟩, h₁, h₂⟩

theorem pair_independent_of_functional_separation {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (l : V →ₗ[k] k) {x y : V}
    (hx : l x ≠ 0) (hy : y ≠ 0) (h : l y = 0) : LinearIndependent k ![x, y] := by
  refine LinearIndependent.pair_iff.2 fun s t e => ?_
  have hs : s = 0 := by simpa [h, hx] using congrArg l e
  exact ⟨hs, by simpa [hs, hy] using e⟩

theorem DifferentialGeneratingSystem.alg_100 (h : DifferentialGeneratingSystem u v φ ψ) : LinearIndependent (ZMod p) ![u, v] :=
  pair_independent_of_functional_separation φ h.phi_apply_ne_zero (fun e => h.psi_apply_ne_zero (by simp [e])) h.eq₁

theorem DifferentialGeneratingSystem.indep' (h : DifferentialGeneratingSystem u v φ ψ) : LinearIndependent (ZMod p) ![φ, ψ] :=
  pair_independent_of_functional_separation (LinearMap.applyₗ u) h.phi_apply_ne_zero h.integrable_base_shift_point.1 h.eq₂

theorem exists_complementary_functional (hφ : etale_chart_condition p φ) (hu : φ u ≠ 0) (wed_100 : v ≠ 0) (h : φ v = 0) : ∃ ψ, DifferentialGeneratingSystem u v φ ψ := by
  obtain ⟨_, ψ, fr, -⟩ := exists_dual_functionals (pair_independent_of_functional_separation φ hu wed_100 h)
  exact ⟨ψ, hφ, fr.integrable_base_shift_point, hu, fr.psi_apply_ne_zero, h, fr.eq₂⟩

theorem exists_generating_vector (hφ : etale_chart_condition p φ) (hu : φ u ≠ 0) (hψ : etale_chart_condition p ψ) (h : ψ u = 0) :
    ∃ v, DifferentialGeneratingSystem u v φ ψ := by
  obtain ⟨_, v, fr, -⟩ := exists_dual_vectors hφ hψ (pair_independent_of_functional_separation (LinearMap.applyₗ u) hu hψ.1 h)
  exact ⟨v, hφ, hψ, hu, fr.psi_apply_ne_zero, fr.eq₁, h⟩

theorem exists_differential_generating_system (hφ : etale_chart_condition p φ) (hu : φ u ≠ 0) : ∃ v ψ, DifferentialGeneratingSystem u v φ ψ := by
  obtain ⟨n, hn⟩ := hφ.2.exists
  exact ⟨e p n, exists_complementary_functional hφ hu (exponent_ne_zero_1 n) hn⟩

theorem exists_nonzero_eval_of_etale_chart (hφ : etale_chart_condition p φ) : ∃ u, φ u ≠ 0 := DFunLike.ne_iff.1 hφ.1

theorem exists_differential_generators_of_ne_zero (hu : u ≠ 0) : ∃ v φ ψ, DifferentialGeneratingSystem u v φ ψ := by
  obtain ⟨n, hn⟩ := DFunLike.ne_iff.1 hu
  obtain ⟨v, ψ, h⟩ := exists_differential_generating_system (u := u) (coordinate_functional_condition n) hn
  exact ⟨v, _, ψ, h⟩

theorem exists_differential_generators_of_etale (hφ : etale_chart_condition p φ) : ∃ u v ψ, DifferentialGeneratingSystem u v φ ψ :=
  (exists_nonzero_eval_of_etale_chart hφ).imp fun _ hu => exists_differential_generating_system hφ hu

theorem exists_generating_vector_covector (hφ : etale_chart_condition p φ) (wed_100 : v ≠ 0) (h : φ v = 0) : ∃ u ψ, DifferentialGeneratingSystem u v φ ψ :=
  (exists_nonzero_eval_of_etale_chart hφ).imp fun _ hu => exists_complementary_functional hφ hu wed_100 h

def singular_chart_submodule (p : ℕ) [Fact p.Prime] : Submodule (ZMod p) (CommonFormallyEtaleHypersurfaceChart p) where
  carrier := {φ | ∀ᶠ n in atTop, φ (e p n) = 0}
  add_mem' hφ hψ := (hφ.and hψ).mono fun n h => by rw [LinearMap.add_apply, h.1, h.2, add_zero]
  zero_mem' := .of_forall fun _ => rfl
  smul_mem' c _ hφ := hφ.mono fun n h => by rw [LinearMap.smul_apply, h, smul_zero]

theorem exists_translate_dist_sq {χ : CommonFormallyEtaleHypersurfaceChart p} (hχ : χ = 0 ∨ etale_chart_condition p χ) (hψ : etale_chart_condition p ψ) (h : ψ v ≠ 0) :
    ∃ N, ∀ n ≥ N, χ (e p n) = 0 ∧ ∃ ψ', etale_chart_condition p ψ' ∧ ψ' v ≠ 0 ∧ ψ' (e p n) ≠ 0 := by
  have h₁ : ∀ᶠ n in atTop, χ (e p n) = 0 := hχ.elim (fun e => e ▸ .of_forall fun _ => rfl) And.right
  have h₂ : ∀ᶠ n in atTop, v n = 0 := by
    simpa only [Nat.cofinite_eq_atTop, Finsupp.mem_support_iff, not_not, Finset.mem_coe] using
      v.support.finite_toSet.eventually_cofinite_notMem
  refine eventually_atTop.1 ?_
  filter_upwards [h₁, h₂, hψ.2] with n hn wed_100 h_loc_11672
  have ne : (ψ + indexed_coordinate_functional p n) v ≠ 0 := by rwa [LinearMap.add_apply, indexed_coordinate_functional, Finsupp.lapply_apply, wed_100, add_zero]
  exact ⟨hn, ψ + indexed_coordinate_functional p n, ⟨fun e => ne (by simp [e]), (singular_chart_submodule p).add_mem hψ.2 (coordinate_functional_condition n).2⟩, ne,
    by simp [h_loc_11672]⟩

end Ari_102.PrimeLocalAnalysis.SymmetricPairing
