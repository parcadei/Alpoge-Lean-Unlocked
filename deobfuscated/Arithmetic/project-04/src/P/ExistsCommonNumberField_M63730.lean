module
public import P.PointsGaloisRelated_M48646
public import P.PrimeResidueRationalBound_M60916

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.LinearRelations

open AbcStatement_1 Matrix WeierstrassCurve

namespace galois_action_on_torsion_coordinates

variable {n : ℕ} [NeZero n]

theorem period_combination_mem (Λ : PeriodPair) (m k : ℤ) : m • Λ.ω₁ + k • Λ.ω₂ ∈ Λ.lattice :=
  Submodule.mem_span_pair.2 ⟨m, k, rfl⟩

theorem scaled_period_sub_mem (Λ : PeriodPair) (c : Fin 2 → ℤ) :
    (c 0 * Λ.ω₁ + c 1 * Λ.ω₂) / n - scaled_period_vector Λ (fun i => (c i : ZMod n)) ∈ Λ.lattice := by
  have wed_100 : ∀ i, (((c i : ZMod n).val : ℕ) : ℂ) = c i - n * ((c i / n : ℤ) : ℂ) := by
    intro i
    have hz : (((c i : ZMod n).val : ℕ) : ℤ) = c i - n * (c i / n) := by
      rw [ZMod.val_intCast, Int.emod_def]
    have := congrArg (Int.cast : ℤ → ℂ) hz
    push_cast at this
    exact this
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have key : (c 0 * Λ.ω₁ + c 1 * Λ.ω₂) / n - scaled_period_vector Λ (fun i => (c i : ZMod n)) =
      (c 0 / n : ℤ) • Λ.ω₁ + (c 1 / n : ℤ) • Λ.ω₂ := by
    simp only [scaled_period_vector, wed_100, zsmul_eq_mul]
    field_simp
    ring
  rw [key]
  exact period_combination_mem Λ _ _

theorem scaled_period_sub_mem_lattice (Λ : PeriodPair) (a b : Fin 2 → ZMod n) :
    scaled_period_vector Λ a + scaled_period_vector Λ b - scaled_period_vector Λ (a + b) ∈ Λ.lattice := by
  have h := scaled_period_sub_mem (n := n) Λ (fun i => ((a i).val : ℤ) + (b i).val)
  have hc : (fun i => ((((a i).val : ℤ) + (b i).val : ℤ) : ZMod n)) = a + b := by
    funext i
    simp
  simp only [hc] at h
  convert h using 2
  simp only [scaled_period_vector]
  push_cast
  ring

theorem nsmul_scaled_period_mem (Λ : PeriodPair) (a : Fin 2 → ZMod n) :
    n • scaled_period_vector Λ a ∈ Λ.lattice := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have key : n • scaled_period_vector Λ a = ((a 0).val : ℤ) • Λ.ω₁ + ((a 1).val : ℤ) • Λ.ω₂ := by
    simp only [scaled_period_vector, nsmul_eq_mul, zsmul_eq_mul]
    push_cast
    field_simp
  rw [key]
  exact period_combination_mem Λ _ _

theorem exists_scaled_period_hom {G : Type*} [AddCommGroup G] (Λ : PeriodPair) (φ : ℂ →+ G)
    (exists_det_difference_representation : ∀ z, φ z = 0 ↔ z ∈ Λ.lattice) (n : ℕ) [NeZero n] :
    ∃ ψ : (Fin 2 → ZMod n) →+ G, ∀ a, ψ a = φ (scaled_period_vector Λ a) :=
  ⟨AddMonoidHom.mk' (fun a => φ (scaled_period_vector Λ a)) fun a b => by
    have h := (exists_det_difference_representation _).2 (scaled_period_sub_mem_lattice Λ a b)
    rw [map_sub, map_add, sub_eq_zero] at h
    exact h.symm, fun _ => rfl⟩

noncomputable def affine_point_base_change (W : WeierstrassCurve Algebraic_1) :
    W.toAffine.Point →+ (W.map (algebraMap Algebraic_1 ℂ)).toAffine.Point :=
  WeierstrassCurve.Affine.Point.map (W' := W) (S := Algebraic_1) (Algebra.ofId Algebraic_1 ℂ)

theorem weierstrass_polynomial_map_injective (W : WeierstrassCurve Algebraic_1) : Function.Injective (affine_point_base_change W) :=
  WeierstrassCurve.Affine.Point.map_injective _

theorem torsion_mem_algebraic_point_range (h_le_675 : weierstrass_descent_condition) {W : WeierstrassCurve Algebraic_1} (hΔ : W.Δ ≠ 0)
    {q : ℕ} (hq : q.Prime) (P : (W.map (algebraMap Algebraic_1 ℂ)).toAffine.Point) (hP : q • P = 0) :
    P ∈ (affine_point_base_change W).range := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨0, map_zero _⟩
  · obtain ⟨⟨x', rfl⟩, y', rfl⟩ := h_le_675 W q x y h hΔ hq hP
    exact ⟨.some x' y' ((WeierstrassCurve.Affine.baseChange_nonsingular (W := W) (Algebra.ofId Algebraic_1 ℂ).injective x' y').mp h), rfl⟩

theorem exists_common_number_field {G : Type*} [AddCommGroup G] {W : WeierstrassCurve Algebraic_1}
    (ψ : G →+ (W.map (algebraMap Algebraic_1 ℂ)).toAffine.Point) (hψ : ∀ g, ψ g ∈ (affine_point_base_change W).range) :
    ∃ e : G →+ W.toAffine.Point, ∀ g, affine_point_base_change W (e g) = ψ g := by
  let E := AddMonoidHom.ofInjective (weierstrass_polynomial_map_injective W)
  refine ⟨E.symm.toAddMonoidHom.comp (ψ.codRestrict _ hψ), fun g => ?_⟩
  have := congrArg Subtype.val (E.apply_symm_apply ⟨ψ g, hψ g⟩)
  simp only [E, AddMonoidHom.ofInjective_apply] at this
  exact this

noncomputable def normalized_x_coordinate {W : WeierstrassCurve Algebraic_1} : W.toAffine.Point → Algebraic_1
  | .zero => 0
  | .some x _ _ => x + W.b₂ / 12

noncomputable def normalized_y_coordinate {W : WeierstrassCurve Algebraic_1} : W.toAffine.Point → Algebraic_1
  | .zero => 0
  | .some x y _ => 2 * y + W.a₁ * x + W.a₃


theorem uniformization_lattice_criterion {W : WeierstrassCurve Algebraic_1} {Λ : PeriodPair}
    {φ : ℂ →+ (W.map (algebraMap Algebraic_1 ℂ)).toAffine.Point} (exists_det_difference_representation : ∀ z, φ z = 0 ↔ z ∈ Λ.lattice)
    (com_102 : ∀ z ∉ Λ.lattice, ∃ h, φ z = .some (Λ.weierstrassP z - (W.map (algebraMap Algebraic_1 ℂ)).b₂ / 12)
      ((Λ.derivWeierstrassP z - (W.map (algebraMap Algebraic_1 ℂ)).a₁ *
        (Λ.weierstrassP z - (W.map (algebraMap Algebraic_1 ℂ)).b₂ / 12) -
          (W.map (algebraMap Algebraic_1 ℂ)).a₃) / 2) h)
    {P : W.toAffine.Point} {z : ℂ} (hPz : affine_point_base_change W P = φ z) :
    (normalized_x_coordinate P : ℂ) = Λ.weierstrassP z ∧ (normalized_y_coordinate P : ℂ) = Λ.derivWeierstrassP z := by
  by_cases hz : z ∈ Λ.lattice
  · have hP : P = 0 := weierstrass_polynomial_map_injective W (by rw [hPz, map_zero, (exists_det_difference_representation z).2 hz])
    subst hP
    exact ⟨(Λ.weierstrassP_coe ⟨z, hz⟩).symm, (Λ.derivWeierstrassP_coe ⟨z, hz⟩).symm⟩
  · obtain ⟨h, hφ⟩ := com_102 z hz
    rcases P with _ | ⟨x, y, hxy⟩
    · exact absurd ((exists_det_difference_representation z).1 (hPz.symm.trans (map_zero _))) hz
    · rw [hφ] at hPz
      change WeierstrassCurve.Affine.Point.some (algebraMap Algebraic_1 ℂ x) (algebraMap Algebraic_1 ℂ y) _ = _
        at hPz
      obtain ⟨hx, hy⟩ := WeierstrassCurve.Affine.Point.some.inj hPz
      rw [map_b₂] at hx hy
      rw [map_a₁, map_a₃] at hy
      change algebraMap Algebraic_1 ℂ (x + W.b₂ / 12) = _ ∧
        algebraMap Algebraic_1 ℂ (2 * y + W.a₁ * x + W.a₃) = _
      simp only [map_add, map_mul, map_div₀, map_ofNat]
      constructor
      · linear_combination hx
      · linear_combination 2 * hy + algebraMap Algebraic_1 ℂ W.a₁ * hx

theorem galois_conjugate_point_coordinates {W : WeierstrassCurve Algebraic_1} {σ : Algebraic_1 ≃ₐ[ℚ] Algebraic_1}
    (hW : W.map (σ : Algebraic_1 →+* Algebraic_1) = W) {P Q : W.toAffine.Point} (hPQ : points_galois_related σ P Q) :
    σ (normalized_x_coordinate P) = normalized_x_coordinate Q ∧ σ (normalized_y_coordinate P) = normalized_y_coordinate Q := by
  have hb : σ W.b₂ = W.b₂ := by simpa using congrArg WeierstrassCurve.b₂ hW
  have h1 : σ W.a₁ = W.a₁ := by simpa using congrArg WeierstrassCurve.a₁ hW
  have h3 : σ W.a₃ = W.a₃ := by simpa using congrArg WeierstrassCurve.a₃ hW
  rcases hPQ with ⟨rfl, rfl⟩ | ⟨x, y, h, h', rfl, rfl⟩
  · exact ⟨map_zero σ, map_zero σ⟩
  · simp only [normalized_x_coordinate, normalized_y_coordinate, map_add, map_mul, map_div₀, map_ofNat, hb, h1, h3]
    exact ⟨trivial, trivial⟩

end galois_action_on_torsion_coordinates

open galois_action_on_torsion_coordinates in
theorem galois_action_on_torsion : galois_action_on_torsion_coordinates := by
  intro h_arg_14285 h_le_675 hAdd W Λ p _ hΔ hp hL
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨φ, hsurj, exists_det_difference_representation, com_102⟩ := h_arg_14285 _ Λ hL
  have hrange : ∀ (q : ℕ) [NeZero q], q.Prime → ∀ a : Fin 2 → ZMod q,
      φ (scaled_period_vector Λ a) ∈ (affine_point_base_change W).range := fun q _ hq a =>
    torsion_mem_algebraic_point_range h_le_675 hΔ hq _ (by rw [← map_nsmul, (exists_det_difference_representation _).2 (nsmul_scaled_period_mem Λ a)])
  obtain ⟨ψ, hψ⟩ := exists_scaled_period_hom Λ φ exists_det_difference_representation p
  obtain ⟨χ, hχ⟩ := exists_scaled_period_hom Λ φ exists_det_difference_representation 2
  obtain ⟨e, he⟩ := exists_common_number_field ψ fun a => hψ a ▸ hrange p Fact.out a
  obtain ⟨T, hT⟩ := exists_common_number_field χ fun h => hχ h ▸ hrange 2 Nat.prime_two h
  have hsum : ∀ h a, affine_point_base_change W (T h + e a) = φ (torsion_period_value Λ h a) := by
    intro h a
    rw [map_add, hT, he, hχ, hψ, torsion_period_value, map_add]
  refine ⟨e, fun h a => normalized_x_coordinate (T h + e a), fun h a => normalized_y_coordinate (T h + e a), ?_, ?_,
    fun h a => uniformization_lattice_criterion exists_det_difference_representation com_102 (hsum h a), ?_⟩
  · intro a b hab
    have hab' := congrArg (affine_point_base_change W) hab
    rw [he, he, hψ, hψ] at hab'
    exact prime_residue_rational_bound p Λ a b ((exists_det_difference_representation _).1 (by rw [map_sub, hab', sub_self]))
  · intro P hP
    obtain ⟨z, hz⟩ := hsurj (affine_point_base_change W P)
    have hpz : p • z ∈ Λ.lattice := by
      rw [← exists_det_difference_representation, map_nsmul, hz, ← map_nsmul, hP, map_zero]
    obtain ⟨m, k, uniform_intermediate_valuation_condition_1⟩ := Submodule.mem_span_pair.1 hpz
    have hn : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
    have hzeq : z = (m * Λ.ω₁ + k * Λ.ω₂) / p := by
      rw [zsmul_eq_mul, zsmul_eq_mul, nsmul_eq_mul] at uniform_intermediate_valuation_condition_1
      rw [eq_div_iff hn]
      linear_combination -uniform_intermediate_valuation_condition_1
    have hsub := scaled_period_sub_mem (n := p) Λ ![m, k]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsub
    rw [← hzeq] at hsub
    refine ⟨fun i => ((![m, k] i : ℤ) : ZMod p), weierstrass_polynomial_map_injective W ?_⟩
    rw [he, hψ, ← hz]
    have h0 := (exists_det_difference_representation _).2 hsub
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  · intro σ g hW hfix hsend h a
    have h2 : 2 • T h = 0 := weierstrass_polynomial_map_injective W (by
      rw [map_nsmul, hT, hχ, ← map_nsmul, (exists_det_difference_representation _).2 (nsmul_scaled_period_mem Λ h), map_zero])
    have h_loc_1091 : points_galois_related σ (T h) (T h) := by
      rcases h_loc_2794 : T h with _ | ⟨u, v, huv⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · rw [h_loc_2794] at h2
        obtain ⟨hu, wed_100⟩ := hfix u v huv h2
        exact Or.inr ⟨u, v, huv, by rw [hu, wed_100]; exact huv, rfl, by simp only [hu, wed_100]⟩
    exact galois_conjugate_point_coordinates hW (hAdd W σ hW _ _ _ _ h_loc_1091 (hsend a))

end Corollaries_1.zilber_pink_conjecture_1.LinearRelations
