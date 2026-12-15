module
public import P.ExistsEmbeddingTensorRetraction_M17216

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace AdditiveGroupFunctorLift

abbrev polynomial_chart_coordinate_space (ρ : ι → MvPolynomial (Fin (r + 1)) k) (b : Fin (r + 1)) (R : Type) [CommRing R]
    [Algebra k R] : Type :=
  {x : Fin (r + 1) → R // x b = 1 ∧ ∀ i, aeval x (ρ i) = 0}

private theorem unit_or_inverse_one_1 {t : ℕ} {R : Type} [CommRing R] (ε : Option (Fin t × Bool)) :
    unit_or_inverse (1 : Fin t → Rˣ) ε = 1 := by
  rcases ε with _ | ⟨j, _ | _⟩ <;> simp [unit_or_inverse]

section Universal
variable {T : PolynomialGroupFunctor ρ} {t : ℕ} {E : AdditiveGroupFunctorLift T t} (hT : ∀ j, T.AnalyticGroupCoordinatesAtOne j)
  (σ : ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R], polynomial_chart_coordinate_space ρ b R → E.WittCoordinateLift R)
  (hσ : ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R] (x : polynomial_chart_coordinate_space ρ b R),
    T.EtaleSolution (E.proj (σ b R x)) b x.1)
  (is_unit_of_matrix_base_change : ∀ (b : Fin (r + 1)) (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) (x : polynomial_chart_coordinate_space ρ b R) (y : polynomial_chart_coordinate_space ρ b S), (∀ l, y.1 l = f (x.1 l)) →
    E.map f (σ b R x) = σ b S y)

include hT in
private theorem normalize_homogeneous_solution {b c : Fin (r + 1)} {R : Type} [CommRing R] [Algebra k R] {x : Fin (r + 1) → R}
    (hx : x b = 1 ∧ ∀ i, aeval x (ρ i) = 0) {u : R} (hu : u * x c = 1) :
    (fun l => u * x l) c = 1 ∧ ∀ i, aeval (fun l => u * x l) (ρ i) = 0 := by
  obtain ⟨P, hP⟩ := T.exists_etale_solution (hT b) hx.1 hx.2
  exact T.etale_solution_reindex_iff (T.smul (hT c) hP hu)

include hT in
private theorem exists_universal_chart_overlap (b c : Fin (r + 1)) :
    ∃ (V : Type) (_ : CommRing V) (_ : Algebra k V) (x : polynomial_chart_coordinate_space ρ b V) (y : polynomial_chart_coordinate_space ρ c V),
      (∀ l, x.1 l = x.1 c * y.1 l) ∧
      (∀ v : V, ∃ (p : MvPolynomial (Fin (r + 1)) k) (n : ℕ), aeval x.1 p = x.1 c ^ n * v) ∧
      ∀ (R : Type) [CommRing R] [Algebra k R] (x' : polynomial_chart_coordinate_space ρ b R) (y' : polynomial_chart_coordinate_space ρ c R),
        (∀ l, x'.1 l = x'.1 c * y'.1 l) → ∃ ψ : V →ₐ[k] R, ∀ l, ψ (x.1 l) = x'.1 l ∧ ψ (y.1 l) = y'.1 l := by
  classical
  let J : Ideal (MvPolynomial (Fin (r + 1)) k) := Ideal.span (insert (X b - 1) (Set.range ρ))
  let A := MvPolynomial (Fin (r + 1)) k ⧸ J
  let g : A := Ideal.Quotient.mk J (X c)
  let V := Localization.Away g
  let pt : Fin (r + 1) → V := fun l => algebraMap A V (Ideal.Quotient.mk J (X l))
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ p, aeval pt p = algebraMap A V (Ideal.Quotient.mk J p) := fun p => by
    have h : (aeval pt : MvPolynomial (Fin (r + 1)) k →ₐ[k] V) =
        (IsScalarTower.toAlgHom k A V).comp (Ideal.Quotient.mkₐ k J) :=
      MvPolynomial.algHom_ext fun l => by simp [pt]; rfl
    exact DFunLike.congr_fun h p
  have hb : pt b = 1 := by
    show algebraMap A V (Ideal.Quotient.mk J (X b)) = 1
    rw [← map_one (algebraMap A V), ← map_one (Ideal.Quotient.mk J)]
    congr 1
    rw [Ideal.Quotient.eq]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hρ : ∀ i, aeval pt (ρ i) = 0 := fun i => by
    have hmem : ρ i ∈ J := Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    rw [exists_ad_nilpotent_eigenvector_of_row_pairings, Ideal.Quotient.eq_zero_iff_mem.2 hmem, map_zero]
  let w : V := IsLocalization.Away.invSelf g
  have hw : w * pt c = 1 := by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf g
  refine ⟨V, inferInstance, inferInstance, ⟨pt, hb, hρ⟩, ⟨fun l => w * pt l, normalize_homogeneous_solution hT ⟨hb, hρ⟩ hw⟩, fun l => ?_,
    fun v => ?_, fun R _ _ x' y' hxy => ?_⟩
  · show pt l = pt c * (w * pt l)
    rw [← mul_assoc, mul_comm (pt c), hw, one_mul]
  · obtain ⟨⟨a, m⟩, wed_100⟩ := IsLocalization.mk'_surjective (Submonoid.powers g) v
    change IsLocalization.mk' V a m = v at wed_100
    subst wed_100
    obtain ⟨n, hn⟩ := m.2
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨p, n, ?_⟩
    show aeval pt p = pt c ^ n * _
    rw [exists_ad_nilpotent_eigenvector_of_row_pairings, ← IsLocalization.mk'_spec' V (Ideal.Quotient.mk J p) m, ← hn, map_pow]
  · have exists_det_difference_representation : J ≤ RingHom.ker (aeval x'.1 : MvPolynomial (Fin (r + 1)) k →ₐ[k] R) := by
      rw [Ideal.span_le]
      rintro p (rfl | ⟨i, rfl⟩)
      · simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, aeval_X, map_one]
        rw [x'.2.1, sub_self]
      · exact x'.2.2 i
    let φ : A →ₐ[k] R := Ideal.Quotient.liftₐ J (aeval x'.1) fun p hp => exists_det_difference_representation hp
    have hφ : ∀ p, φ (Ideal.Quotient.mk J p) = aeval x'.1 p := fun p => rfl
    have hu : IsUnit (φ g) := by
      rw [hφ, aeval_X]
      exact IsUnit.of_mul_eq_one (y'.1 b) (by rw [← hxy b, x'.2.1])
    let ψ : V →ₐ[k] R := IsLocalization.Away.liftAlgHom g hu
    have hψ : ∀ a, ψ (algebraMap A V a) = φ a := fun a => by simp [ψ]
    have h_loc_18357 : ∀ l, ψ (pt l) = x'.1 l := fun l => by
      show ψ (algebraMap A V _) = _
      rw [hψ, hφ, aeval_X]
    have hw' : ψ w * x'.1 c = 1 := by rw [← h_loc_18357 c, ← map_mul, hw, map_one]
    refine ⟨ψ, fun l => ⟨h_loc_18357 l, ?_⟩⟩
    show ψ (w * pt l) = y'.1 l
    rw [map_mul, h_loc_18357, hxy l]
    linear_combination (y'.1 l) * hw'

include hT hσ in
private theorem exists_units_witt_transform_sub {b c : Fin (r + 1)} {R : Type} [CommRing R] [Algebra k R] (x : polynomial_chart_coordinate_space ρ b R)
    (y : polynomial_chart_coordinate_space ρ c R) (hxy : ∀ l, x.1 l = x.1 c * y.1 l) :
    ∃ s : Fin t → Rˣ, σ b R x - σ c R y = E.witt_transform_of_linear_independent (.ofMul s) := by
  obtain ⟨P, hP⟩ := T.exists_etale_solution (hT b) x.2.1 x.2.2
  have hu : y.1 b * x.1 c = 1 := by rw [mul_comm, ← hxy, x.2.1]
  have hPc : T.EtaleSolution P c y.1 := by
    have h := T.smul (hT c) hP hu
    convert h using 1
    funext l
    rw [Pi.smul_apply, smul_eq_mul, hxy l, ← mul_assoc, hu, one_mul]
  have h0 : E.proj (σ b R x - σ c R y) = 0 := by
    rw [map_sub, T.ext (hσ b R x) hP, T.ext (hσ c R y) hPc, sub_self]
  obtain ⟨s, hs⟩ := (E.exact _).1 h0
  exact ⟨s.toMul, hs.symm⟩

include is_unit_of_matrix_base_change in
private theorem coordinate_map_compatible {b c : Fin (r + 1)} {V R : Type} [CommRing V] [Algebra k V] [CommRing R]
    [Algebra k R] (ψ : V →ₐ[k] R) (x : polynomial_chart_coordinate_space ρ b V) (y : polynomial_chart_coordinate_space ρ c V) (x' : polynomial_chart_coordinate_space ρ b R)
    (y' : polynomial_chart_coordinate_space ρ c R) (hx : ∀ l, x'.1 l = ψ (x.1 l)) (hy : ∀ l, y'.1 l = ψ (y.1 l)) (s : Fin t → Vˣ)
    (s' : Fin t → Rˣ) (hs : σ b V x - σ c V y = E.witt_transform_of_linear_independent (.ofMul s))
    (hs' : σ b R x' - σ c R y' = E.witt_transform_of_linear_independent (.ofMul s')) (ε : Option (Fin t × Bool)) :
    unit_or_inverse s' ε = ψ (unit_or_inverse s ε) := by
  have h : E.witt_transform_of_linear_independent (.ofMul s') = E.map ψ (E.witt_transform_of_linear_independent (.ofMul s)) := by
    rw [← hs', ← hs, map_sub, is_unit_of_matrix_base_change b V R ψ x x' hx, is_unit_of_matrix_base_change c V R ψ y y' hy]
  rw [E.map_units_compatibility] at h
  obtain rfl := Additive.ofMul.injective (E.algebra_map_injective h)
  exact unit_or_inverse_map (ψ : V →+* R) s ε

include hT hσ is_unit_of_matrix_base_change in
private theorem coordinate_transition_compatible (b c : Fin (r + 1)) (ε : Option (Fin t × Bool)) :
    ∃ (n : ℕ) (A : MvPolynomial (Fin (r + 1)) k), ∀ (R : Type) [CommRing R] [Algebra k R] (x : polynomial_chart_coordinate_space ρ b R)
      (y : polynomial_chart_coordinate_space ρ c R), (∀ l, x.1 l = x.1 c * y.1 l) → ∀ s : Fin t → Rˣ,
      σ b R x - σ c R y = E.witt_transform_of_linear_independent (.ofMul s) → aeval x.1 A = x.1 c ^ n * unit_or_inverse s ε := by
  obtain ⟨V, _, _, definable_exists_coordinates, integer_constraint_entry, hrel, hnum, hlift⟩ := exists_universal_chart_overlap hT b c
  obtain ⟨sum_mul_map_sub_sum, intermediate_field_valuation_condition_holds_3⟩ := exists_units_witt_transform_sub hT σ hσ definable_exists_coordinates integer_constraint_entry hrel
  obtain ⟨A, n, hA⟩ := hnum (unit_or_inverse sum_mul_map_sub_sum ε)
  refine ⟨n, A, fun R _ _ x y hxy s hs => ?_⟩
  obtain ⟨ψ, hψ⟩ := hlift R x y hxy
  rw [coordinate_map_compatible σ is_unit_of_matrix_base_change ψ definable_exists_coordinates integer_constraint_entry x y (fun l => (hψ l).1.symm) (fun l => (hψ l).2.symm) sum_mul_map_sub_sum s intermediate_field_valuation_condition_holds_3 hs ε,
    ← (hψ c).1, ← map_pow, ← map_mul, ← hA, comp_aeval_apply]
  exact congrArg (fun f => aeval f A) (funext fun l => (hψ l).1.symm)

include hT hσ is_unit_of_matrix_base_change in
private theorem projective_coordinate_transition (N₁ : ℕ)
    (A : Fin (r + 1) → Fin (r + 1) → Option (Fin t × Bool) → MvPolynomial (Fin (r + 1)) k)
    (hA : ∀ b c ε (R : Type) [CommRing R] [Algebra k R] (x : polynomial_chart_coordinate_space ρ b R) (y : polynomial_chart_coordinate_space ρ c R),
      (∀ l, x.1 l = x.1 c * y.1 l) → ∀ s : Fin t → Rˣ, σ b R x - σ c R y = E.witt_transform_of_linear_independent (.ofMul s) →
      aeval x.1 (A b c ε) = x.1 c ^ N₁ * unit_or_inverse s ε)
    (b b' b'' : Fin (r + 1)) (ε : Option (Fin t × Bool)) :
    ∃ m : ℕ, ∀ (R : Type) [CommRing R] [Algebra k R] (x : polynomial_chart_coordinate_space ρ b R) (x' : polynomial_chart_coordinate_space ρ b' R),
      (∀ l, x.1 l = x.1 b' * x'.1 l) → ∀ s : Fin t → Rˣ, σ b R x - σ b' R x' = E.witt_transform_of_linear_independent (.ofMul s) →
      x.1 b'' ^ m * (aeval x.1 (A b b'' ε) - x.1 b' ^ N₁ * aeval x'.1 (A b' b'' ε) * unit_or_inverse s ε) = 0 := by
  obtain ⟨V, _, _, definable_exists_coordinates, integer_constraint_entry, hrel, -, hlift⟩ := exists_universal_chart_overlap hT b b'
  obtain ⟨sum_mul_map_sub_sum, intermediate_field_valuation_condition_holds_3⟩ := exists_units_witt_transform_sub hT σ hσ definable_exists_coordinates integer_constraint_entry hrel
  let W := Localization.Away (definable_exists_coordinates.1 b'')
  let φ : V →ₐ[k] W := IsScalarTower.toAlgHom k V W
  have h_loc_3382 : ∀ {c : Fin (r + 1)} (z : polynomial_chart_coordinate_space ρ c V),
      (fun l => φ (z.1 l)) c = 1 ∧ ∀ i, aeval (fun l => φ (z.1 l)) (ρ i) = 0 := fun z =>
    ⟨by simp [z.2.1], fun i => by rw [← comp_aeval_apply, z.2.2 i, map_zero]⟩
  let w : polynomial_chart_coordinate_space ρ b W := ⟨fun l => φ (definable_exists_coordinates.1 l), h_loc_3382 definable_exists_coordinates⟩
  let w' : polynomial_chart_coordinate_space ρ b' W := ⟨fun l => φ (integer_constraint_entry.1 l), h_loc_3382 integer_constraint_entry⟩
  let gi : W := IsLocalization.Away.invSelf (definable_exists_coordinates.1 b'')
  have hgi : gi * w.1 b'' = 1 := by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf _
  let z : polynomial_chart_coordinate_space ρ b'' W := ⟨fun l => gi * w.1 l, normalize_homogeneous_solution hT w.2 hgi⟩
  have h_loc_6676 : ∀ l, w.1 l = w.1 b' * w'.1 l := fun l => by
    show φ _ = φ _ * φ _
    rw [← map_mul, ← hrel]
  have hwz : ∀ l, w.1 l = w.1 b'' * z.1 l := fun l => by
    show w.1 l = w.1 b'' * (gi * w.1 l)
    rw [← mul_assoc, mul_comm (w.1 b''), hgi, one_mul]
  have h_loc_6570 : ∀ l, w'.1 l = w'.1 b'' * z.1 l := fun l => by
    show w'.1 l = w'.1 b'' * (gi * w.1 l)
    linear_combination (-(w'.1 b'') * gi) * h_loc_6676 l + (gi * w'.1 l) * h_loc_6676 b'' - (w'.1 l) * hgi
  obtain ⟨t₁, ht₁⟩ := exists_units_witt_transform_sub hT σ hσ w z hwz
  obtain ⟨t₂, ht₂⟩ := exists_units_witt_transform_sub hT σ hσ w' z h_loc_6570
  let sigma_mem_subring : Fin t → Wˣ := fun j => Units.map (φ : V →* W) (sum_mul_map_sub_sum j)
  have h_ne_zero_245 : σ b W w - σ b' W w' = E.witt_transform_of_linear_independent (.ofMul sigma_mem_subring) := by
    have h : σ b W w - σ b' W w' = E.map φ (E.witt_transform_of_linear_independent (.ofMul sum_mul_map_sub_sum)) := by
      rw [← intermediate_field_valuation_condition_holds_3, map_sub, is_unit_of_matrix_base_change b V W φ definable_exists_coordinates w (fun l => rfl), is_unit_of_matrix_base_change b' V W φ integer_constraint_entry w' (fun l => rfl)]
    rw [h, E.map_units_compatibility]
  have ht : t₁ = sigma_mem_subring * t₂ := by
    apply Additive.ofMul.injective
    apply E.algebra_map_injective
    rw [← ht₁, ofMul_mul, map_add, ← h_ne_zero_245, ← ht₂, sub_add_sub_cancel]
  have house_zero_2 : algebraMap V W (aeval definable_exists_coordinates.1 (A b b'' ε) - definable_exists_coordinates.1 b' ^ N₁ * aeval integer_constraint_entry.1 (A b' b'' ε) * unit_or_inverse sum_mul_map_sub_sum ε)
      = 0 := by
    have e1 := hA b b'' ε W w z hwz t₁ ht₁
    have e2 := hA b' b'' ε W w' z h_loc_6570 t₂ ht₂
    have finite_prime_condition_of_max_valuation_diff : φ (unit_or_inverse sum_mul_map_sub_sum ε) = unit_or_inverse sigma_mem_subring ε := (unit_or_inverse_map (φ : V →+* W) sum_mul_map_sub_sum ε).symm
    change φ _ = 0
    rw [map_sub, map_mul, map_mul, map_pow, comp_aeval_apply, comp_aeval_apply, finite_prime_condition_of_max_valuation_diff]
    change aeval w.1 _ - w.1 b' ^ N₁ * aeval w'.1 _ * _ = 0
    rw [e1, e2, ht, unit_or_inverse_mul, h_loc_6676 b'']
    ring
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (definable_exists_coordinates.1 b'')) W _).1 house_zero_2
  refine ⟨m, fun R _ _ x x' hxx' s hs => ?_⟩
  obtain ⟨ψ, hψ⟩ := hlift R x x' hxx'
  have hx : x.1 = fun l => ψ (definable_exists_coordinates.1 l) := funext fun l => (hψ l).1.symm
  have hx' : x'.1 = fun l => ψ (integer_constraint_entry.1 l) := funext fun l => (hψ l).2.symm
  have h := congrArg ψ hm
  rw [map_zero] at h
  simp only [map_mul, map_sub, map_pow, comp_aeval_apply] at h
  rw [coordinate_map_compatible σ is_unit_of_matrix_base_change ψ definable_exists_coordinates integer_constraint_entry x x' (fun l => (hψ l).1.symm) (fun l => (hψ l).2.symm) sum_mul_map_sub_sum s intermediate_field_valuation_condition_holds_3 hs ε, hx, hx']
  exact h

end Universal

variable {T : PolynomialGroupFunctor ρ} {t : ℕ} {E : AdditiveGroupFunctorLift T t}

theorem exists_affine_chart_sections (hT : ∀ j, T.AnalyticGroupCoordinatesAtOne j) (hE : E.field_vector_matrix_condition) : Nonempty E.AffineChartSections := by
  choose σ hσ is_unit_of_matrix_base_change using hE
  choose n A hA using fun b c ε => coordinate_transition_compatible hT σ hσ is_unit_of_matrix_base_change b c ε
  obtain ⟨N₁, hN₁⟩ : ∃ N₁, ∀ b c ε, n b c ε ≤ N₁ :=
    ⟨Finset.univ.sup fun q : Fin (r + 1) × Fin (r + 1) × Option (Fin t × Bool) => n q.1 q.2.1 q.2.2,
      fun b c ε => Finset.le_sup (f := fun q : Fin (r + 1) × Fin (r + 1) × Option (Fin t × Bool) =>
        n q.1 q.2.1 q.2.2) (Finset.mem_univ (b, c, ε))⟩
  obtain ⟨A', hA', h_ne_zero_385⟩ : ∃ A' : Fin (r + 1) → Fin (r + 1) → Option (Fin t × Bool) → MvPolynomial (Fin (r + 1)) k,
      (∀ b c ε (R : Type) [CommRing R] [Algebra k R] (x : polynomial_chart_coordinate_space ρ b R) (y : polynomial_chart_coordinate_space ρ c R),
        (∀ l, x.1 l = x.1 c * y.1 l) → ∀ s : Fin t → Rˣ, σ b R x - σ c R y = E.witt_transform_of_linear_independent (.ofMul s) →
        aeval x.1 (A' b c ε) = x.1 c ^ N₁ * unit_or_inverse s ε) ∧ ∀ b c, A' b c none = X c ^ N₁ := by
    refine ⟨fun b c ε => ε.elim (X c ^ N₁) fun e => X c ^ (N₁ - n b c (some e)) * A b c (some e),
      fun b c ε R _ _ x y hxy s hs => ?_, fun b c => rfl⟩
    rcases ε with _ | e
    · simp
    · show aeval x.1 (X c ^ (N₁ - n b c (some e)) * A b c (some e)) = _
      rw [map_mul, map_pow, aeval_X, hA b c (some e) R x y hxy s hs, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel (hN₁ b c (some e))]
  choose m hm using fun b b' b'' ε => projective_coordinate_transition hT σ hσ is_unit_of_matrix_base_change N₁ A' hA' b b' b'' ε
  obtain ⟨M, hM, h_monic_27⟩ : ∃ M, M ≠ 0 ∧ ∀ b b' b'' ε, m b b' b'' ε ≤ M :=
    ⟨(Finset.univ.sup fun q : Fin (r + 1) × Fin (r + 1) × Fin (r + 1) × Option (Fin t × Bool) =>
      m q.1 q.2.1 q.2.2.1 q.2.2.2) + 1, Nat.succ_ne_zero _, fun b b' b'' ε =>
      (Finset.le_sup (f := fun q : Fin (r + 1) × Fin (r + 1) × Fin (r + 1) × Option (Fin t × Bool) =>
        m q.1 q.2.1 q.2.2.1 q.2.2.2) (Finset.mem_univ (b, b', b'', ε))).trans (Nat.le_succ _)⟩
  refine ⟨{
    sec := σ
    proj_sec_etale_solution := hσ
    map_section := is_unit_of_matrix_base_change
    N := N₁ + M
    H := fun b c ε => X c ^ M * A' b c ε
    coefficient_none_eq_pow := fun b c => ?_
    etale_solution_spec := ?_
    aeval_chart_transition := ?_
    etale_solution_zero_coord := ?_ }⟩
  · rw [h_ne_zero_385, ← pow_add, Nat.add_comm M N₁]
  · intro b R _ _ Q x hx ε
    have hxx : ∀ l, x l = x b * x l := fun l => by rw [(T.etale_solution_reindex_iff hx).1, one_mul]
    obtain ⟨s, hs⟩ := exists_units_witt_transform_sub hT σ hσ ⟨x, T.etale_solution_reindex_iff hx⟩ ⟨x, T.etale_solution_reindex_iff hx⟩ hxx
    have hs1 : s = 1 := by
      apply Additive.ofMul.injective
      apply E.algebra_map_injective
      rw [← hs, sub_self, ofMul_one, map_zero]
    have e := hA' b b ε R ⟨x, T.etale_solution_reindex_iff hx⟩ ⟨x, T.etale_solution_reindex_iff hx⟩ hxx s hs
    dsimp only at e
    rw [map_mul, map_pow, aeval_X, e, hs1, unit_or_inverse_one_1, (T.etale_solution_reindex_iff hx).1]
    simp
  · intro b b' R _ _ Q x x' hx hx' s hs b'' ε
    have hxx : ∀ l, x l = x b' * x' l := fun l => congrFun (T.integral_scheme_condition_1 hx hx') l
    have e := hm b b' b'' ε R ⟨x, T.etale_solution_reindex_iff hx⟩ ⟨x', T.etale_solution_reindex_iff hx'⟩ hxx s hs
    dsimp only at e
    have e' : x b'' ^ M * (aeval x (A' b b'' ε) - x b' ^ N₁ * aeval x' (A' b' b'' ε) * unit_or_inverse s ε) = 0 := by
      rw [← Nat.sub_add_cancel (h_monic_27 b b' b'' ε), pow_add, mul_assoc, e, mul_zero]
    simp only [map_mul, map_pow, aeval_X]
    rw [hxx b''] at e' ⊢
    linear_combination e'
  · intro b c L _ _ Q x hx hc ε
    simp only [map_mul, map_pow, aeval_X, hc, zero_pow hM, zero_mul]

end AdditiveGroupFunctorLift
end Corollaries_1.LogCotangent_1
