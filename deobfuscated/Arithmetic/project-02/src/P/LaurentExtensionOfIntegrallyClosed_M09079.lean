import P.SliceDeltaEqFiberDelta_M26123

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
open Genus_1 ArithmeticProducts
open Hyperbolic_1 (Space_1)

theorem laurent_extension_of_integrally_closed (fl : differential_field_condition) (fn : number_field_subfield_condition) {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A}
    (hA : laurent_subalgebra_condition A γ) (hk : 0 < k) (hφ : laurent_series_condition k φ.1) (hf : laurent_series_condition (k + 1) f.1) (hn : IsIntegrallyClosed A)
    {B : Type} {U : BoundaryClosedFlags B 1} {u : B → GaloisEquivariantPlaneData k d} {T : BoundaryClosedFlags (B × ℂ × ℂ) 2} {x : B} (hx : x ∈ U.Ω)
    (hu : alg_hom_eq_of_separable_pow (u x).1 φ f = 0) (hp : ∀ z, T.p z = ![U.p z.1 0, z.2.1])
    (h_mem_2487 : T.Ω = {z | z.1 ∈ U.Ω ∧ MvPolynomial.eval (T.p z) T.Δ ≠ 0 ∧ ((u z.1).F z.2.1).IsRoot z.2.2})
    (hs : ∀ z ∈ T.Ω, ((u z.1).F z.2.1).Separable) : ∃ w : B × ℂ × ℂ → A →ₐ[ℂ] ℂ,
      (∀ z ∈ (fiber_flags U T Prod.fst x).Ω, w z φ = z.2.1 ∧ w z f = z.2.2) ∧
      ∀ t, MvPolynomial.eval t (fiber_flags U T Prod.fst x).Δ ≠ 0 →
        BijOn w ((fiber_flags U T Prod.fst x).exists_nearby_value_with_bounded_finset t) (homogeneous_system_of_integral_extension φ (t 0)) := by
  obtain ⟨-, v, -, -, wed_100, -⟩ := fn A γ k d φ f (u x) hA hk hφ hf hu hn
  have hF := ((fl A γ k φ f hA hk hφ hf).2.2.2 d (u x) hu).2
  have hw : ∀ z ∈ (fiber_flags U T Prod.fst x).Ω, v z.2 φ = z.2.1 ∧ v z.2 f = z.2.2 := by
    rintro z ⟨hz, rfl⟩
    exact wed_100 z.2 ⟨mem_univ _, hs z hz, (h_mem_2487.subset hz).2.2⟩
  have hlo_133 : ∀ t z, z ∈ (fiber_flags U T Prod.fst x).exists_nearby_value_with_bounded_finset t ↔ z ∈ (fiber_flags U T Prod.fst x).Ω ∧ z.2.1 = t 0 := fun t z => by
    simp [BoundaryClosedFlags.exists_nearby_value_with_bounded_finset, fiber_flags, hp, funext_iff, Fin.forall_fin_one]
  refine ⟨fun z => v z.2, hw, fun t ht => ⟨fun z hz => ?_, fun z hz z' hz' h => ?_, fun w hw' => ?_⟩⟩
  · exact (hw z hz.1).1.trans ((hlo_133 t z).1 hz).2
  · refine Prod.ext (hz.1.2.trans hz'.1.2.symm) (Prod.ext ?_ ?_)
    · rw [((hlo_133 t z).1 hz).2, ((hlo_133 t z').1 hz').2]
    · rw [← (hw z hz.1).2, ← (hw z' hz'.1).2]
      exact congrArg (· f) h
  · have hmem : ∀ y, ((u x).F (t 0)).IsRoot y → (x, t 0, y) ∈ T.Ω := fun y hy =>
      h_mem_2487.superset ⟨hx, by rwa [hp, ← eval_fiber_discriminant U T Prod.fst], hy⟩
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root ((u x).F (t 0))
      (natDegree_pos_iff_degree_pos.1 (hk.trans_eq (hF (t 0)).2.1.symm)).ne'
    have hb := (hF (t 0)).2.2 (hs (x, t 0, y) (hmem y hy))
    have hz : (x, t 0, w f) ∈ (fiber_flags U T Prod.fst x).Ω :=
      ⟨hmem _ (by simpa using (mem_rootSet.1 (hb.mapsTo hw')).2), rfl⟩
    exact ⟨_, (hlo_133 t _).2 ⟨hz, rfl⟩, hb.injOn (hw _ hz).1 hw' (hw _ hz).2⟩

end w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
