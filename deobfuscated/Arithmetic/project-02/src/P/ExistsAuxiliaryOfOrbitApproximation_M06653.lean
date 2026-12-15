import P.ModelLiftingPrinciples_M25476

noncomputable section

namespace w_arith.uniform_bombieri_lang

open w_arith.ValuedFieldExtensions_1

namespace polynomial_constraint_of_analytic_bounds

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def ev {p : ℕ} (D : Fin p → Derivation L K K) : Module.Dual K (⋀[K]^p Ω[K⁄L]) :=
  exteriorPower.alternatingMapToDual K Ω[K⁄L] p fun a => (D a).liftKaehlerDifferential

lemma eval_wedge_eq_derivation_det {p : ℕ} (D : Fin p → Derivation L K K) (y : Fin p → K) :
    ev D (w_arith.V.SchemeSetting_1.wedgeD_1 L p y) = row_100 D y := by
  rw [ev, w_arith.V.SchemeSetting_1.wedgeD_1, exteriorPower.alternatingMapToDual_apply_ιMulti, row_100,
    ← Matrix.det_transpose]
  congr 1
  ext i j
  simp

lemma wedge_determinant_product {t p : ℕ} (D : Fin p → Derivation L K K) (c : Fin t → K) (y : Fin t → Fin p → K) :
    ev D (gram_form_eq_quadratic_of_sum L c y) = ∑ a, c a * row_100 D (y a) := by
  simp [gram_form_eq_quadratic_of_sum, map_sum, map_smul, eval_wedge_eq_derivation_det]

lemma exists_auxiliary_of_orbit_approximation {p : ℕ} (ω : ⋀[K]^p Ω[K⁄L]) :
    ∃ (t : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K), ω = gram_form_eq_quadratic_of_sum L c y := by
  have hlo_136 := exteriorPower.ιMulti_span_of_span (R := K) (n := p)
    (hs := KaehlerDifferential.span_range_derivation L K)
  have hω : ω ∈ Submodule.span K (exteriorPower.ιMulti K p ''
      {a | Set.range a ⊆ Set.range (KaehlerDifferential.D L K)}) := by
    rw [hlo_136]; trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    choose y hy using fun i => ha ⟨i, rfl⟩
    have : a = fun i => KaehlerDifferential.D L K (y i) := funext fun i => (hy i).symm
    subst this
    exact ⟨1, fun _ => 1, fun _ => y, by simp [gram_form_eq_quadratic_of_sum, w_arith.V.SchemeSetting_1.wedgeD_1]⟩
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp [gram_form_eq_quadratic_of_sum]⟩
  | add x w _ _ hx hw =>
    obtain ⟨t, c, y, rfl⟩ := hx
    obtain ⟨t', c', y', rfl⟩ := hw
    refine ⟨t + t', Fin.append c c', Fin.append y y', ?_⟩
    simp [gram_form_eq_quadratic_of_sum, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  | smul r x _ hx =>
    obtain ⟨t, c, y, rfl⟩ := hx
    exact ⟨t, fun a => r * c a, y, by simp [gram_form_eq_quadratic_of_sum, Finset.smul_sum, mul_smul]⟩

def derivations_of_transcendence_basis {n : ℕ} {D : Fin n → Derivation L K K} {z : Fin n → K} (h : derivation_coordinate_condition D z) :
    Module.Basis (Fin n) K Ω[K⁄L] :=
  Module.Basis.mk (v := fun i => KaehlerDifferential.D L K (z i))
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg k
      have := congrArg (D k).liftKaehlerDifferential hg
      simpa [map_sum, h.1] using this)
    (by
      refine le_trans (le_of_eq (KaehlerDifferential.span_range_derivation L K).symm) ?_
      rw [Submodule.span_le]
      rintro _ ⟨w, rfl⟩
      rw [h.2 w]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

lemma differential_repr_eq_derivation {n : ℕ} {D : Fin n → Derivation L K K} {z : Fin n → K} (h : derivation_coordinate_condition D z)
    (w : K) (k : Fin n) : (derivations_of_transcendence_basis h).repr (KaehlerDifferential.D L K w) k = D k w := by
  have e : KaehlerDifferential.D L K w = ∑ i, D i w • derivations_of_transcendence_basis h i := by
    rw [h.2 w]; simp [derivations_of_transcendence_basis]
  rw [e, Module.Basis.repr_sum_self]

lemma exterior_repr_eq_sum {t p n : ℕ} {D : Fin n → Derivation L K K} {z : Fin n → K} (h : derivation_coordinate_condition D z)
    (c : Fin t → K) (y : Fin t → Fin p → K) (s : Set.powersetCard (Fin n) p) :
    ((derivations_of_transcendence_basis h).exteriorPower p).repr (gram_form_eq_quadratic_of_sum L c y) s =
      ∑ a, c a * row_100 (D ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm s)) (y a) := by
  rw [exteriorPower.basis_repr_apply]
  simp only [gram_form_eq_quadratic_of_sum, map_sum, map_smul, smul_eq_mul, w_arith.V.SchemeSetting_1.wedgeD_1,
    exteriorPower.ιMultiDual_apply_ιMulti, Module.Basis.coord_apply, differential_repr_eq_derivation, row_100]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Matrix.det_transpose]
  rfl

end polynomial_constraint_of_analytic_bounds

theorem polynomial_constraint_of_analytic_bounds : explicit_finite_place_condition := by
  intro L K _ _ _ _ p
  refine ⟨fun ω => polynomial_constraint_of_analytic_bounds.exists_auxiliary_of_orbit_approximation ω,
    fun t t' c y c' y' => ⟨fun hf D => ?_, fun n D z h blo_104 => ?_⟩⟩
  · have := congrArg (polynomial_constraint_of_analytic_bounds.ev D) hf
    simpa [polynomial_constraint_of_analytic_bounds.wedge_determinant_product] using this
  · refine ((polynomial_constraint_of_analytic_bounds.derivations_of_transcendence_basis h).exteriorPower p).ext_elem_iff.mpr fun s => ?_
    rw [polynomial_constraint_of_analytic_bounds.exterior_repr_eq_sum, polynomial_constraint_of_analytic_bounds.exterior_repr_eq_sum]
    exact blo_104 _ (Set.powersetCard.ofFinEmbEquiv.symm s).injective

end w_arith.uniform_bombieri_lang
