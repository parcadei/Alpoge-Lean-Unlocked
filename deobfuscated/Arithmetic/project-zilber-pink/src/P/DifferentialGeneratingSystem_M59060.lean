module

public import P.LocalComponentLifting_M74226

@[expose] public section

open Filter
namespace Ari_102.PrimeLocalAnalysis.SymmetricPairing
section GaloisEquivariantPlaneData
variable {k V X : Type*} [Field k] [AddCommGroup V] [Module k V] {P : Submodule k V}
  {B : V → V → X} (symm : ∀ u v, B u v = B v u)
  (scale : ∀ (c : k) u v, c ≠ 0 → B (c • u) v = B u v)
  (finite_polynomial_system_estimate : ∀ u ∈ P, ∀ v ∈ P, LinearIndependent k ![u, v] → B (u + v) v = B u v)
include symm scale finite_polynomial_system_estimate
theorem pairing_shear_invariant {u v : V} (hu : u ∈ P) (wed_100 : v ∈ P) (h : LinearIndependent k ![u, v])
    {a : k} (ha : a ≠ 0) (b : k) : B (a • u + b • v) v = B u v := by
  by_cases hb : b = 0
  · rw [hb, zero_smul, add_zero, scale a u v ha]
  calc B (a • u + b • v) v = B (a • u + b • v) (b • v) := by
        rw [symm _ (b • v), scale b v _ hb, symm]
    _ = B (a • u) (b • v) := finite_polynomial_system_estimate _ (P.smul_mem a hu) _ (P.smul_mem b wed_100)
        ((LinearIndependent.pair_smul_smul_iff ha.isUnit (Ne.isUnit hb)).2 h)
    _ = B u v := by rw [scale a u _ ha, symm u (b • v), scale b v u hb, symm]
theorem invariant_basis_change {u v : V} (hu : u ∈ P) (wed_100 : v ∈ P) (h : LinearIndependent k ![u, v])
    {a b c d : k} (ha : a ≠ 0) (det : a * d ≠ b * c) :
    B (a • u + b • v) (c • u + d • v) = B u v := by
  have hvx : LinearIndependent k ![v, a • u + b • v] := by
    simpa using (LinearIndependent.pair_add_smul_add_smul_iff (0 : k) 1 a b).2
      ⟨h, by simpa using ha.symm⟩
  have e : a • (c • u + d • v) = (a * d - b * c) • v + c • (a • u + b • v) := by module
  calc B (a • u + b • v) (c • u + d • v)
      = B ((a * d - b * c) • v + c • (a • u + b • v)) (a • u + b • v) := by
        rw [← e, scale a _ _ ha, symm]
    _ = B (a • u + b • v) v := by
        rw [pairing_shear_invariant symm scale finite_polynomial_system_estimate wed_100 (P.add_mem (P.smul_mem a hu) (P.smul_mem b wed_100)) hvx
          (sub_ne_zero.mpr det) c, symm]
    _ = B u v := pairing_shear_invariant symm scale finite_polynomial_system_estimate hu wed_100 h ha b
theorem common_measure_projective_identity {u v u' v' : V} (hu : u ∈ P) (wed_100 : v ∈ P) (h : LinearIndependent k ![u, v])
    (hs : Submodule.span k {u, v} = Submodule.span k {u', v'}) : B u v = B u' v' := by
  have m : ∀ {x y z w : V}, Submodule.span k {x, y} = Submodule.span k {z, w} →
      ∃ a b c d : k, a • x + b • y = z ∧ c • x + d • y = w := fun {x y z w} hs => by
    have m := fun {q} (hq : q ∈ ({z, w} : Set V)) => Submodule.mem_span_pair.1
      (hs.ge (Submodule.subset_span hq) : q ∈ Submodule.span k {x, y})
    obtain ⟨⟨a, b, h₁⟩, c, d, h₂⟩ := And.intro (m (q := z) (by simp)) (m (q := w) (by simp))
    exact ⟨a, b, c, d, h₁, h₂⟩
  obtain ⟨a, b, c, d, rfl, rfl⟩ := m hs
  obtain ⟨α, β, γ, δ, hα, hγ⟩ := m hs.symm
  have det := ((LinearIndependent.pair_add_smul_add_smul_iff a b c d).1
    ((LinearIndependent.pair_add_smul_add_smul_iff α β γ δ).1 (by rwa [hα, hγ])).1).2
  by_cases ha : a = 0
  · have hbc : b * c ≠ 0 := by simpa [ha] using det.symm
    rw [ha, zero_smul, zero_add, scale b v _ (left_ne_zero_of_mul hbc), symm v,
      pairing_shear_invariant symm scale finite_polynomial_system_estimate hu wed_100 h (right_ne_zero_of_mul hbc) d]
  · exact (invariant_basis_change symm scale finite_polynomial_system_estimate hu wed_100 h ha det).symm
end GaloisEquivariantPlaneData
variable {p : ℕ} [Fact p.Prime] {u v : finite_coordinate_space p} {φ ψ : CommonFormallyEtaleHypersurfaceChart p}
structure DifferentialGeneratingSystem (u v : finite_coordinate_space p) (φ ψ : CommonFormallyEtaleHypersurfaceChart p) : Prop where
  integrable_point_shift_base : etale_chart_condition p φ
  integrable_base_shift_point : etale_chart_condition p ψ
  phi_apply_ne_zero : φ u ≠ 0
  psi_apply_ne_zero : ψ v ≠ 0
  eq₁ : φ v = 0
  eq₂ : ψ u = 0
theorem DifferentialGeneratingSystem.symm (h : DifferentialGeneratingSystem u v φ ψ) : DifferentialGeneratingSystem v u ψ φ :=
  ⟨h.integrable_base_shift_point, h.integrable_point_shift_base, h.psi_apply_ne_zero, h.phi_apply_ne_zero, h.eq₂, h.eq₁⟩
theorem coordinate_functional_pairing {i j : ℕ} (h : i ≠ j) : DifferentialGeneratingSystem (e p i) (e p j) (indexed_coordinate_functional p i) (indexed_coordinate_functional p j) :=
  ⟨coordinate_functional_condition i, coordinate_functional_condition j, by simp, by simp, by simp [h], by simp [Ne.symm h]⟩
theorem projective_pair_generates {s t : OnePoint (ZMod p)} (h : s ≠ t) :
    DifferentialGeneratingSystem (projective_line_vector_1 s) (projective_line_vector_1 t) (projective_functional t) (projective_functional s) :=
  ⟨projective_point_condition_2 t, projective_point_condition_2 s, fun h' => h (projective_pairing_eq_zero_iff.mp h').symm,
    fun h' => h (projective_pairing_eq_zero_iff.mp h'), projective_pairing_eq_zero_iff.mpr rfl, projective_pairing_eq_zero_iff.mpr rfl⟩
theorem span_pair_add_smul {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (x y : V) (c : k) :
    Submodule.span k {x, y} = Submodule.span k {x + c • y, y} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;>
    rintro _ (rfl | rfl) <;> simp only [SetLike.mem_coe, Submodule.mem_span_pair]
  exacts [⟨1, -c, by module⟩, ⟨0, 1, by module⟩, ⟨1, c, by module⟩, ⟨0, 1, by module⟩]
theorem span_projective_line_vectors (c : ZMod p) : Submodule.span (ZMod p) {e p 0, e p 1} =
    Submodule.span (ZMod p) {projective_line_vector_1 c, projective_line_vector_1 OnePoint.infty} :=
  span_pair_add_smul (e p 0) (e p 1) c
theorem span_projective_functionals (c : ZMod p) : Submodule.span (ZMod p) {indexed_coordinate_functional p 0, indexed_coordinate_functional p 1} =
    Submodule.span (ZMod p) {projective_functional OnePoint.infty, projective_functional c} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;>
    rintro _ (rfl | rfl) <;> simp only [SetLike.mem_coe, Submodule.mem_span_pair]
  exacts [⟨1, 0, by simp [projective_functional]⟩, ⟨c, -1, by simp [projective_functional]⟩, ⟨1, 0, by simp [projective_functional]⟩,
    ⟨c, -1, by simp [projective_functional, sub_eq_add_neg]⟩]
theorem DifferentialGeneratingSystem.exists_chart_action_on_coordinates (h : DifferentialGeneratingSystem u v φ ψ) (h₁ : φ u = 1) (h₂ : ψ v = 1) : ∃ g : residue_linear_subgroup p,
    g.1 (e p 0) = u ∧ g.1 (e p 1) = v ∧ chart_action_reindex g (indexed_coordinate_functional p 0) = φ ∧ chart_action_reindex g (indexed_coordinate_functional p 1) = ψ := by
  obtain ⟨g, hg⟩ := residue_linear_subgroup.linear_independent_of_local_matrix (n := 2) ![u, v] ![φ, ψ]
    (fun i => by fin_cases i; exacts [h.integrable_point_shift_base, h.integrable_base_shift_point])
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [h₁, h₂, h.eq₁, h.eq₂])
  simp [Fin.forall_fin_two] at hg
  exact ⟨g, hg.1.1, hg.2.1, hg.1.2, hg.2.2⟩
theorem exists_dual_functionals (h : LinearIndependent (ZMod p) ![u, v]) :
    ∃ φ ψ, DifferentialGeneratingSystem u v φ ψ ∧ φ u = 1 ∧ ψ v = 1 := by
  obtain ⟨φ, hfin, hφ⟩ := exists_separating_linear_forms (n := 2) ![u, v] h
  simp [Fin.forall_fin_two] at hφ
  exact ⟨φ 0, φ 1, ⟨hfin 0, hfin 1, by simp [hφ], by simp [hφ], hφ.1.2, hφ.2.1⟩, hφ.1.1, hφ.2.2⟩
theorem exists_dual_vectors (hφ : etale_chart_condition p φ) (hψ : etale_chart_condition p ψ)
    (h : LinearIndependent (ZMod p) ![φ, ψ]) : ∃ u v, DifferentialGeneratingSystem u v φ ψ ∧ φ u = 1 ∧ ψ v = 1 := by
  obtain ⟨w, hw⟩ := exists_dual_vectors_of_linear_independent (n := 2) ![φ, ψ] h
  simp [Fin.forall_fin_two] at hw
  exact ⟨w 0, w 1, ⟨hφ, hψ, by simp [hw], by simp [hw], hw.1.2, hw.2.1⟩, hw.1.1, hw.2.2⟩
theorem pair_independent_of_functional_separation {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (l : V →ₗ[k] k) {x y : V}
    (hx : l x ≠ 0) (hy : y ≠ 0) (h : l y = 0) : LinearIndependent k ![x, y] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  obtain rfl : s = 0 := by simpa [h, hx] using congrArg l hst
  simpa [hy] using hst
theorem DifferentialGeneratingSystem.alg_100 (h : DifferentialGeneratingSystem u v φ ψ) : LinearIndependent (ZMod p) ![u, v] :=
  pair_independent_of_functional_separation φ h.phi_apply_ne_zero (fun wed_100 => h.psi_apply_ne_zero (by rw [wed_100, map_zero])) h.eq₁
theorem DifferentialGeneratingSystem.indep' (h : DifferentialGeneratingSystem u v φ ψ) : LinearIndependent (ZMod p) ![φ, ψ] :=
  pair_independent_of_functional_separation (Module.Dual.eval (ZMod p) (finite_coordinate_space p) u) h.phi_apply_ne_zero h.integrable_base_shift_point.1 h.eq₂
theorem exists_complementary_functional (hφ : etale_chart_condition p φ) (hu : φ u ≠ 0) (wed_100 : v ≠ 0) (h : φ v = 0) :
    ∃ ψ, DifferentialGeneratingSystem u v φ ψ := by
  obtain ⟨_, ψ, hfr, _, _⟩ := exists_dual_functionals (pair_independent_of_functional_separation φ hu wed_100 h)
  exact ⟨ψ, hφ, hfr.integrable_base_shift_point, hu, hfr.psi_apply_ne_zero, h, hfr.eq₂⟩
theorem exists_generating_vector (hφ : etale_chart_condition p φ) (hu : φ u ≠ 0) (hψ : etale_chart_condition p ψ) (h : ψ u = 0) :
    ∃ v, DifferentialGeneratingSystem u v φ ψ := by
  obtain ⟨_, v, hfr, _, _⟩ :=
    exists_dual_vectors hφ hψ (pair_independent_of_functional_separation (Module.Dual.eval (ZMod p) (finite_coordinate_space p) u) hu hψ.1 h)
  exact ⟨v, hφ, hψ, hu, hfr.psi_apply_ne_zero, hfr.eq₁, h⟩
theorem exists_differential_generating_system (hφ : etale_chart_condition p φ) (hu : φ u ≠ 0) : ∃ v ψ, DifferentialGeneratingSystem u v φ ψ := by
  obtain ⟨n, hn⟩ := hφ.2.exists
  exact ⟨e p n, exists_complementary_functional hφ hu (exponent_ne_zero_1 n) hn⟩
theorem exists_nonzero_eval_of_etale_chart (hφ : etale_chart_condition p φ) : ∃ u, φ u ≠ 0 := by
  by_contra! hc
  exact hφ.1 (LinearMap.ext hc)
theorem exists_differential_generators_of_ne_zero (hu : u ≠ 0) : ∃ v φ ψ, DifferentialGeneratingSystem u v φ ψ := by
  obtain ⟨n, hn⟩ := Finsupp.ne_iff.1 hu
  obtain ⟨v, ψ, h⟩ := exists_differential_generating_system (coordinate_functional_condition n) (u := u) hn
  exact ⟨v, _, ψ, h⟩
theorem exists_differential_generators_of_etale (hφ : etale_chart_condition p φ) : ∃ u v ψ, DifferentialGeneratingSystem u v φ ψ := by
  obtain ⟨u, hu⟩ := exists_nonzero_eval_of_etale_chart hφ
  exact ⟨u, exists_differential_generating_system hφ hu⟩
theorem exists_generating_vector_covector (hφ : etale_chart_condition p φ) (wed_100 : v ≠ 0) (h : φ v = 0) : ∃ u ψ, DifferentialGeneratingSystem u v φ ψ := by
  obtain ⟨u, hu⟩ := exists_nonzero_eval_of_etale_chart hφ
  exact ⟨u, exists_complementary_functional hφ hu wed_100 h⟩
def singular_chart_submodule (p : ℕ) [Fact p.Prime] : Submodule (ZMod p) (CommonFormallyEtaleHypersurfaceChart p) where
  carrier := {φ | ∀ᶠ n in atTop, φ (e p n) = 0}
  add_mem' hφ hψ := (hφ.and hψ).mono fun n h => by rw [LinearMap.add_apply, h.1, h.2, add_zero]
  zero_mem' := .of_forall fun _ => rfl
  smul_mem' c _ hφ := hφ.mono fun n h => by rw [LinearMap.smul_apply, h, smul_zero]
theorem exists_translate_dist_sq {χ : CommonFormallyEtaleHypersurfaceChart p} (hχ : χ = 0 ∨ etale_chart_condition p χ) (hψ : etale_chart_condition p ψ) (h : ψ v ≠ 0) :
    ∃ N, ∀ n ≥ N, χ (e p n) = 0 ∧ ∃ ψ', etale_chart_condition p ψ' ∧ ψ' v ≠ 0 ∧ ψ' (e p n) ≠ 0 := by
  obtain ⟨M, hM⟩ := v.support.bddAbove
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hχ.elim (fun h => .of_forall fun n => by simp [h]) (·.2)).and (hψ.2.and
      ((eventually_gt_atTop M).mono fun n hn =>
      Finsupp.notMem_support_iff.1 fun h => (hM h).not_gt hn)))
  refine ⟨N, fun n hn => ⟨(hN n hn).1, ψ + indexed_coordinate_functional p n, ?_⟩⟩
  have h₁ : (ψ + indexed_coordinate_functional p n) v ≠ 0 := by simpa [indexed_coordinate_functional, (hN n hn).2.2]
  refine ⟨⟨fun h₀ => h₁ (by rw [h₀, LinearMap.zero_apply]), ?_⟩, h₁, by simp [(hN n hn).2.1]⟩
  filter_upwards [hψ.2, eventually_gt_atTop n] with m hm hmn
  simp [hm, hmn.ne]
end Ari_102.PrimeLocalAnalysis.SymmetricPairing
