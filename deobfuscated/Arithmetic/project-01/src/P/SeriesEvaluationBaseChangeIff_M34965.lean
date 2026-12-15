import P.AnalyticLocalSection_M94713

set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace ProjectiveVarieties_1
namespace PolynomialReindexing

theorem eval_jacobian_minor_eq_det {N c : ℕ} {A J k : Type} [CommRing A] [CommRing k] (G : J → is_polynomial_map N A) (ι : Fin c → J)
    (κ : Fin c → Fin N) (φ : A →+* k) (x : Fin N → k) :
    eval₂ φ x (row_100 G ι κ) = (Matrix.of fun i j => eval₂ φ x (pderiv (κ j) (G (ι i)))).det :=
  (eval₂Hom φ x).map_det _

theorem eval_jacobian_minor_vanishes {N c : ℕ} {A J k : Type} [CommRing A] [Field k] (G : J → is_polynomial_map N A) (hG : polynomial_map_family_bound c G)
    (φ : A →+* k) (x : Fin N → k) (hx : power_series_evaluation_condition (gen G) φ x) (ι : Fin (c + 1) → J) (κ : Fin (c + 1) → Fin N) :
    eval₂ φ x (row_100 G ι κ) = 0 := by
  obtain ⟨ι₀, infinite_place_bounds_1, h, hh, eva_108⟩ := hG k φ x hx
  have h0 : eval₂ φ x h ≠ 0 := by
    intro z
    apply eva_108
    rw [eval₂_mul, z, zero_mul]
  have hz : ∀ j, eval₂ φ x (G j) = 0 := fun j => hx.2 _ (Ideal.subset_span ⟨j, rfl⟩)
  choose q hq using fun j => Ideal.mem_span_range_iff_exists_fun.1 (hh j)
  rw [eval_jacobian_minor_eq_det]
  have key : (Matrix.of fun i j => eval₂ φ x (pderiv (κ j) (G (ι i)))) =
      (Matrix.of fun (i : Fin (c + 1)) (t : Fin c) => (eval₂ φ x h)⁻¹ * eval₂ φ x (q (ι i) t)) *
        (Matrix.of fun (t : Fin c) (j : Fin (c + 1)) => eval₂ φ x (pderiv (κ j) (G (ι₀ t)))) := by
    ext i j
    have e := congrArg (fun f => eval₂Hom φ x (pderiv (κ j) f)) (hq (ι i))
    simp only [map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Function.comp, coe_eval₂Hom, hz,
      zero_mul, add_zero] at e
    simp only [Matrix.mul_apply, Matrix.of_apply, mul_assoc]
    rw [← Finset.mul_sum, e, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
  by_contra hd
  have hu := (Matrix.isUnit_iff_isUnit_det _).2 (IsUnit.mk0 _ hd)
  have hr := Matrix.rank_of_isUnit _ hu
  rw [key] at hr
  have h1 := (Matrix.rank_mul_le_left
    (Matrix.of fun (i : Fin (c + 1)) (t : Fin c) => (eval₂ φ x h)⁻¹ * eval₂ φ x (q (ι i) t))
    (Matrix.of fun (t : Fin c) (j : Fin (c + 1)) => eval₂ φ x (pderiv (κ j) (G (ι₀ t))))).trans
    (Matrix.rank_le_width _)
  rw [hr, Fintype.card_fin] at h1
  omega

theorem series_evaluation_base_change_iff {N : ℕ} {A B J k : Type} [CommRing A] [CommRing B] [Fintype J] [Field k] (gb : polynomial_system_jacobian_and_base_change) (G : J → is_polynomial_map N A)
    (ψ : A →+* B) (φ : B →+* k) (x : Fin N → k) :
    power_series_evaluation_condition (gen (eval_eq_zero_of_aeval_eq_zero_of_indep ψ G)) φ x ↔ x ≠ 0 ∧ ∀ j, eval₂ (φ.comp ψ) x (G j) = 0 := by
  rw [((gb N B J (eval_eq_zero_of_aeval_eq_zero_of_indep ψ G)).1 k φ x).1]
  simp only [eval_eq_zero_of_aeval_eq_zero_of_indep, eval₂_map]

theorem homogeneous_system_specialization_1 {N c d : ℕ} {A E L J : Type} [CommRing A] [Field E] [Field L] [Fintype J] (gb : polynomial_system_jacobian_and_base_change)
    (nz : affine_ratio_polynomial_system_condition) (G : J → is_polynomial_map N A) (hG : ∀ j, (G j).IsHomogeneous d) (ε : A →+* E) (hε : Function.Injective ε)
    (φ : A →+* L) (hs : polynomial_map_family_bound c (eval_eq_zero_of_aeval_eq_zero_of_indep φ G)) : polynomial_map_family_condition c (eval_eq_zero_of_aeval_eq_zero_of_indep ε G) := by
  classical
  let H : J ⊕ ((Fin c → J) × (Fin c → Fin N)) → is_polynomial_map N A := Sum.elim G fun p => row_100 G p.1 p.2
  obtain ⟨u, e, hu, hl⟩ := nz N A _ L H (Sum.elim (fun _ => d) fun _ => c * (d - 1)) φ
    (by
      rintro (j | p)
      · exact hG j
      · exact (gb N A J G).2.2.1 d c hG p.1 p.2)
    (by
      intro k _ ψ x hx
      rw [((gb N A _ H).1 k (ψ.comp φ) x).1] at hx
      obtain ⟨ι, κ, h, -, eva_108⟩ := hs k ψ x ((series_evaluation_base_change_iff gb G φ ψ x).2 ⟨hx.1, fun j => hx.2 (Sum.inl j)⟩)
      apply eva_108
      have := hx.2 (Sum.inr (ι, κ))
      rw [eval₂_mul, ((gb N A J G).2.2.2 L φ).2.1, eval₂_map]
      exact mul_eq_zero_of_right _ this)
  intro k _ ψ x hx
  by_contra hn
  rw [series_evaluation_base_change_iff gb] at hx
  have hon : power_series_evaluation_condition (gen H) (ψ.comp ε) x := by
    rw [((gb N A _ H).1 k (ψ.comp ε) x).1]
    refine ⟨hx.1, ?_⟩
    rintro (j | p)
    · exact hx.2 j
    · by_contra hp
      refine hn ⟨p.1, p.2, ?_⟩
      rw [((gb N A J G).2.2.2 E ε).2.1, eval₂_map]
      exact hp
  apply hx.1
  funext l
  have h1 := hon.2 _ (hl l)
  rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X] at h1
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exfalso
    apply hu
    have : u = 0 := (ψ.injective.comp hε) (by simpa using h2)
    rw [this, map_zero]
  · exact eq_zero_of_pow_eq_zero h2

end PolynomialReindexing

open PolynomialReindexing in
theorem equivariant_domain_map_field_condition : polynomial_system_jacobian_and_base_change → analytic_polynomial_condition → projective_polynomial_condition → affine_ratio_polynomial_system_condition → local_section_polynomial_condition_1 → EquivariantDomainMap → analytic_polynomial_hypothesis_6 := by
  intro gb bounded_relation_complexity_of_section_coordinate ge nz subgroup_image_eq_orbit weierstrass_invariants_and_torsion_mem N c d A E J _ _ _ _ _ _ _ G hG
  classical
  have hε : Function.Injective (algebraMap A E) := IsFractionRing.injective A E
  haveI : CharZero E := charZero_of_injective_ringHom hε
  obtain ⟨e₀, u₁, hu₁, h₁⟩ := weierstrass_invariants_and_torsion_mem N A J G (fun _ => d) hG
  obtain ⟨q, z, hz, finite_index_system_data, hu₂, h₂⟩ := subgroup_image_eq_orbit N A J Unit ((Fin (c + 1) → J) × (Fin (c + 1) → Fin N) × Fin N) G (fun _ => d)
    (fun p _ => X p.2.2 ^ e₀ * row_100 G p.1 p.2.1) (fun _ => 0) hG
  refine ⟨u₁ * finite_index_system_data, mul_ne_zero hu₁ hu₂, fun L _ φ hφ hs => ?_⟩
  rw [map_mul] at hφ
  refine ge N c E J _ (homogeneous_system_specialization_1 gb nz G hG _ hε φ hs) fun ι κ l => ⟨e₀, ?_⟩
  obtain ⟨a, ha⟩ := h₂ L φ (right_ne_zero_of_mul hφ) (fun _ => 1) (fun _ => isHomogeneous_one _ _) (by
    rintro ⟨ι, κ, l⟩
    have h_exists_135 := bounded_relation_complexity_of_section_coordinate N c L J (eval_eq_zero_of_aeval_eq_zero_of_indep φ G) hs (row_100 (eval_eq_zero_of_aeval_eq_zero_of_indep φ G) ι κ) (AlgebraicClosure L) (algebraMap _ _)
      fun x hx => eval_jacobian_minor_vanishes _ hs _ x hx ι κ
    have hh : (row_100 (eval_eq_zero_of_aeval_eq_zero_of_indep φ G) ι κ).IsHomogeneous ((c + 1) * (d - 1)) :=
      (gb N L J (eval_eq_zero_of_aeval_eq_zero_of_indep φ G)).2.2.1 d (c + 1) (fun j => (hG j).map φ) ι κ
    have hm := (h₁ L φ (left_ne_zero_of_mul hφ) (e₀ + (c + 1) * (d - 1)) (Nat.le_add_right _ _)).1
      (X l ^ e₀ * row_100 (eval_eq_zero_of_aeval_eq_zero_of_indep φ G) ι κ) ((isHomogeneous_X_pow l e₀).mul hh)
      ((exists_nsmul_mem_lattice_span (gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ G))).mul_mem_left _ h_exists_135)
    simpa only [Finset.univ_unique, Finset.sum_singleton, mul_one, map_mul, map_pow, map_X,
      ((gb N A J G).2.2.2 L φ).2.1] using hm)
  have hex : ∃ t, z t () ≠ 0 := by
    by_contra hn
    push Not at hn
    have := ha ()
    simp [hn] at this
  obtain ⟨t, ht⟩ := hex
  have hc : z t () = C ((z t ()).coeff 0) :=
    totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 ((hz t).1 ()))
  have hb : (z t ()).coeff 0 ≠ 0 := by
    intro h0
    apply ht
    rw [hc, h0, C_0]
  have hb' : algebraMap A E ((z t ()).coeff 0) ≠ 0 := fun h0 => hb (hε (by simpa using h0))
  have hm := (hz t).2 (ι, κ, l)
  simp only [Finset.univ_unique, Finset.sum_singleton] at hm
  have hm' := Ideal.mem_map_of_mem (map (σ := Fin N) (algebraMap A E)) hm
  rw [← ((gb N A J G).2.2.2 E (algebraMap A E)).1] at hm'
  have par_101 := Ideal.mul_mem_right (C (algebraMap A E ((z t ()).coeff 0))⁻¹) _ hm'
  have e1 : map (σ := Fin N) (algebraMap A E) (z t default) = C (algebraMap A E ((z t ()).coeff 0)) := by
    rw [← map_C (σ := Fin N), ← hc]
  rw [map_mul, e1, mul_assoc, ← C_mul, mul_inv_cancel₀ hb', C_1, mul_one, map_mul, map_pow, map_X,
    ← ((gb N A J G).2.2.2 E (algebraMap A E)).2.1] at par_101
  exact par_101

end ProjectiveVarieties_1
