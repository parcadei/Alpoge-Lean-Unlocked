module
public import P.PairedCoordinateIndex_M97412

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open NumberField IsDedekindDomain MvPolynomial Module ProperIntegralSchemeData Height

private theorem prime_power_window_bounds_1 {G : ℕ → ℕ} (hG : EffectiveForm_1.Num_100 G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := Nat.le_add_right b 2
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem le_iterate_of_prime_power_window_3 {G : ℕ → ℕ} (hG : EffectiveForm_1.Num_100 G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (prime_power_window_bounds_1 hG _)

private theorem mul_le_lift_1 {G G' : ℕ → ℕ} (h : EffectiveForm_1.Lift G G') (g : ℕ) : g * G g ≤ G' g := by
  have hG := h.1
  have h1 : g * G g ≤ G g * G g := Nat.mul_le_mul_right _ (prime_power_window_bounds_1 hG g)
  have h2 : G g * G g ≤ (G g + 2) ^ (G g + 2) :=
    calc G g * G g ≤ (G g + 2) * (G g + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ = (G g + 2) ^ 2 := (sq _).symm
      _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : G (G g) ≤ G^[99] g := by
    rw [show 99 = 97 + 2 from rfl, Function.iterate_add_apply]
    exact le_iterate_of_prime_power_window_3 hG _ _
  exact h1.trans (h2.trans ((hG.2 _).trans (h3.trans (h.2 g))))

variable {k : Type} [Field k] [NumberField k]

omit [NumberField k] in
private theorem exists_int_expansion_of_mem_adjoin (θ : 𝓞 k) {z : k}
    (hz : z ∈ Algebra.adjoin ℤ {(θ : k)}) :
    ∃ n : Fin ((minpoly ℤ (θ : k)).natDegree + 1) → ℤ,
      z = ∑ l, (n l : k) * (θ : k) ^ (l : ℕ) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨p, rfl⟩ := hz
  have h_monic_17 : (minpoly ℤ (θ : k)).Monic := minpoly.monic (RingOfIntegers.isIntegral_coe θ)
  refine ⟨fun l => (p %ₘ minpoly ℤ (θ : k)).coeff l, ?_⟩
  have hlt : (p %ₘ minpoly ℤ (θ : k)).natDegree < (minpoly ℤ (θ : k)).natDegree + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le p h_monic_17)
  change Polynomial.aeval (θ : k) p = _
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval ℤ (θ : k)),
    Polynomial.aeval_eq_sum_range' hlt, ← Fin.sum_univ_eq_sum_range]
  simp [zsmul_eq_mul]

omit [NumberField k] in
private theorem exists_uniform_power_expansion (θ : 𝓞 k) {R : ℕ}
    (hR : ∀ c : 𝓞 k, (R : 𝓞 k) * c ∈ Algebra.adjoin ℤ {θ}) :
    ∃ L : ℕ, ∀ c : 𝓞 k, ∃ n : Fin (L + 1) → ℤ,
      (R : k) * c = ∑ l, (n l : k) * (θ : k) ^ (l : ℕ) := by
  refine ⟨_, fun c => exists_int_expansion_of_mem_adjoin θ ?_⟩
  have h := hR c
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h ⊢
  obtain ⟨p, hp⟩ := h
  refine ⟨p, ?_⟩
  have h' := congrArg (algebraMap (𝓞 k) k) hp
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_natCast] at h'
  rw [← h']
  exact Polynomial.aeval_algebraMap_apply k θ p

private theorem eval_homogeneous_mul_1 {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {G : MvPolynomial σ R} {e : ℕ} (hG : G.IsHomogeneous e) (c : S)
    (z : σ → S) : eval₂ f (fun i => c * z i) G = c ^ e * eval₂ f z G := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hG.degree_eq_sum_deg_support hd]
  ring

private def double_interval_index (M : ℕ) (i : Fin (M + 1)) : Fin (2 * M + 1 + 1) :=
  ⟨2 * i, by have := i.isLt; omega⟩

private def doubled_index (M : ℕ) (i : Fin (M + 1)) : Fin (2 * M + 1 + 1) :=
  ⟨2 * i + 1, by have := i.isLt; omega⟩

private theorem integral_parameter_coordinate_apply {M : ℕ} (θ : 𝓞 k) {F : Type} [Field F] [Algebra k F]
    (y : Fin (M + 1) → F) (i : Fin (M + 1)) : integral_parameter_coordinate M θ y (double_interval_index M i) = y i := by
  unfold integral_parameter_coordinate
  rw [show (double_interval_index M i : ℕ) % 2 = 0 by simp only [double_interval_index, Fin.val_mk]; omega, pow_zero,
    mul_one]
  congr 1
  exact Fin.ext (by simp only [double_interval_index, Fin.val_mk]; omega)

private theorem integral_parameter_coordinate_pair {M : ℕ} (θ : 𝓞 k) {F : Type} [Field F] [Algebra k F]
    (y : Fin (M + 1) → F) (i : Fin (M + 1)) :
    integral_parameter_coordinate M θ y (doubled_index M i) = y i * algebraMap k F (θ : k) := by
  unfold integral_parameter_coordinate
  rw [show (doubled_index M i : ℕ) % 2 = 1 by simp only [doubled_index, Fin.val_mk]; omega, pow_one]
  congr 2
  exact Fin.ext (by simp only [doubled_index, Fin.val_mk]; omega)

private noncomputable def integral_coordinate_mv_polynomial (M L : ℕ) (n : 𝓞 k → Fin (L + 1) → ℤ)
    (G : MvPolynomial (Fin (M + 1)) (𝓞 k)) (b : Fin (M + 1)) :
    MvPolynomial (Fin (2 * M + 1 + 1)) ℤ :=
  ∑ l : Fin (L + 1), X (doubled_index M b) ^ (l : ℕ) * X (double_interval_index M b) ^ (L - l) *
    rename (double_interval_index M) (∑ α ∈ G.support, monomial α (n (G.coeff α) l))

omit [NumberField k] in
private theorem homogeneous_integral_transform {M L e : ℕ} (n : 𝓞 k → Fin (L + 1) → ℤ)
    {G : MvPolynomial (Fin (M + 1)) (𝓞 k)} (hG : G.IsHomogeneous e) (b : Fin (M + 1)) :
    (integral_coordinate_mv_polynomial M L n G b).IsHomogeneous (e + L) := by
  refine IsHomogeneous.sum _ _ _ fun l _ => ?_
  have hl : (l : ℕ) + (L - l) + e = e + L := by have := l.is_le; omega
  rw [← hl]
  refine ((isHomogeneous_X_pow _ _).mul (isHomogeneous_X_pow _ _)).mul
    (IsHomogeneous.rename_isHomogeneous
      (IsHomogeneous.sum _ _ _ fun α hα => isHomogeneous_monomial _ ?_))
  exact (hG.degree_eq_sum_deg_support hα).symm

private theorem integral_parameter_coordinate_formula {M L R : ℕ} {θ : 𝓞 k} {n : 𝓞 k → Fin (L + 1) → ℤ}
    (hn : ∀ c : 𝓞 k, (R : k) * c = ∑ l, (n c l : k) * (θ : k) ^ (l : ℕ))
    (G : MvPolynomial (Fin (M + 1)) (𝓞 k)) (b : Fin (M + 1)) {F : Type} [Field F]
    [Algebra k F] (y : Fin (M + 1) → F) :
    aeval (integral_parameter_coordinate M θ y) (integral_coordinate_mv_polynomial M L n G b) =
      R * y b ^ L * aeval y (G.map (algebraMap (𝓞 k) k)) := by
  have h_loc_18099 : integral_parameter_coordinate M θ y ∘ double_interval_index M = y := funext (integral_parameter_coordinate_apply θ y)
  have key : ∀ c : 𝓞 k,
      ∑ l : Fin (L + 1), ((n c l : ℤ) : F) * algebraMap k F (θ : k) ^ (l : ℕ) =
        (R : F) * algebraMap k F (algebraMap (𝓞 k) k c) := by
    intro c
    have h := congrArg (algebraMap k F) (hn c)
    simp only [map_mul, map_natCast, map_sum, map_intCast, map_pow] at h
    exact h.symm
  have ten_101 : ∀ l : Fin (L + 1), (y b * algebraMap k F (θ : k)) ^ (l : ℕ) * y b ^ (L - l) =
      y b ^ L * algebraMap k F (θ : k) ^ (l : ℕ) := by
    intro l
    rw [mul_pow, show y b ^ L = y b ^ (l : ℕ) * y b ^ (L - l) from by
      rw [← pow_add, Nat.add_sub_cancel' l.is_le]]
    ring
  simp only [integral_coordinate_mv_polynomial, map_sum, map_mul, map_pow, aeval_X, aeval_rename, h_loc_18099,
    aeval_monomial, integral_parameter_coordinate_apply, integral_parameter_coordinate_pair, algebraMap_int_eq, eq_intCast,
    Finsupp.prod]
  rw [aeval_def, eval₂_map, eval₂_eq]
  simp_rw [ten_101, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  calc ∑ l : Fin (L + 1), y b ^ L * algebraMap k F (θ : k) ^ (l : ℕ) *
        (((n (G.coeff α) l : ℤ) : F) * ∏ i ∈ α.support, y i ^ α i)
      = y b ^ L * (∏ i ∈ α.support, y i ^ α i) *
          ∑ l : Fin (L + 1),
            ((n (G.coeff α) l : ℤ) : F) * algebraMap k F (θ : k) ^ (l : ℕ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ = _ := by
        rw [key]
        simp only [RingHom.coe_comp, Function.comp_apply]
        ring

variable {V : ProperIntegralSchemeData k} {D : V.X.IdealSheafData}

private def normalized_moment_condition (d : V.PrimitiveElementDerivationData D) (R L : ℕ) : Prop :=
  ∀ (G : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ),
    G.IsHomogeneous e → V.mem_witt_ideal_saturation D G → ∀ b : Fin (V.M + 1),
    ∃ g : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ, g.IsHomogeneous (e + L) ∧
      V.ideal_sheaf_polynomial_condition d.θ D g ∧
      ∀ (F : Type) [Field F] [Algebra k F] (y : Fin (V.M + 1) → F),
        aeval (integral_parameter_coordinate V.M d.θ y) g = R * y b ^ L * aeval y (G.map (algebraMap (𝓞 k) k))

private theorem exists_degree_bound_of_adjoin (d : V.PrimitiveElementDerivationData D) {R : ℕ}
    (hR : ∀ c : 𝓞 k, (R : 𝓞 k) * c ∈ Algebra.adjoin ℤ {d.θ}) : ∃ L, normalized_moment_condition d R L := by
  obtain ⟨L, h_loc_16179⟩ := exists_uniform_power_expansion d.θ hR
  choose n hn using h_loc_16179
  refine ⟨L, fun G e hG h_loc_10308 b => ⟨integral_coordinate_mv_polynomial V.M L n G b,
    homogeneous_integral_transform n hG b, ?_, fun F _ _ y => integral_parameter_coordinate_formula hn G b y⟩⟩
  intro x hx j hxj
  obtain ⟨c, hc, h_le_1258⟩ := h_loc_10308.2 x hx _ hxj
  let u : k := ((d.θ : k) ^ (j.val % 2))⁻¹
  have h_loc_24996 : (fun i => V.exists_homogeneous_tensor_poly d.θ i / V.exists_homogeneous_tensor_poly d.θ j) = integral_parameter_coordinate V.M d.θ
      (fun i => algebraMap k V.K u *
        (V.coord i / V.coord ⟨j / 2, by have := j.isLt; omega⟩)) := by
    have h_ne_zero_1249 : algebraMap k V.K (d.θ : k) ≠ 0 :=
      (map_ne_zero _).2 (by exact_mod_cast d.theta_ne_zero)
    funext i
    have h0 := V.diagonal_generator_ne_zero_1 0
    have h1 := V.diagonal_generator_ne_zero_1 ⟨j / 2, by have := j.isLt; omega⟩
    have h2 := V.diagonal_generator_ne_zero_1 ⟨i / 2, by have := i.isLt; omega⟩
    simp only [exists_homogeneous_tensor_poly, integral_parameter_coordinate, u, map_inv₀, map_pow]
    field_simp
  have hmem : (R : V.K) * (algebraMap k V.K u *
      (V.coord b / V.coord ⟨j / 2, by have := j.isLt; omega⟩)) ^ L * algebraMap k V.K u ^ e ∈
      Algebra.adjoin k (Set.range fun i =>
        V.coord i / V.coord ⟨j / 2, by have := j.isLt; omega⟩) :=
    Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ R)
      (Subalgebra.pow_mem _ (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ u)
        (Algebra.subset_adjoin (Set.mem_range_self b))) _))
      (Subalgebra.pow_mem _ (Subalgebra.algebraMap_mem _ u) _)
  obtain ⟨s, hs⟩ := (V.chart_relation_iff _ _).2 hmem x hxj
  refine ⟨s * c, Ideal.mul_mem_left _ s hc, ?_⟩
  rw [h_loc_24996, integral_parameter_coordinate_formula hn G b, aeval_def, eval₂_map,
    eval_homogeneous_mul_1 _ hG, ← eval₂_map, ← aeval_def, ← h_le_1258, map_mul, hs]
  ring

private theorem aeval_scaled_algebra_map_of_homogeneous {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n) (t : S)
    (z : σ → S) : aeval (fun i => t * z i) p = t ^ n * aeval z p := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i ∈ m.support, m i = n := by
    by_contra h
    exact (mem_support_iff.mp hm) (hp.coeff_eq_zero h)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

private theorem le_one_of_mul_le_self {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a x : Γ}
    (ha : a ≠ 0) (h : a * x ≤ a) : x ≤ 1 :=
  calc x = a⁻¹ * (a * x) := (inv_mul_cancel_left₀ ha x).symm
    _ ≤ a⁻¹ * a := mul_le_mul_right h _
    _ = 1 := inv_mul_cancel₀ ha

private theorem lt_one_of_mul_lt {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a x : Γ}
    (h : a * x < a) : x < 1 :=
  lt_of_not_ge fun hx => h.not_ge (by simpa using mul_le_mul_right hx a)

private theorem valuation_aeval_map_le_one {F : Type} [Field F] [NumberField F] {σ : Type*}
    (v : HeightOneSpectrum (𝓞 F)) (p : MvPolynomial σ ℤ) {z : σ → F}
    (hz : ∀ i, v.valuation F (z i) ≤ 1) : v.valuation F (aeval z p) ≤ 1 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h : aeval z (C a) = algebraMap (𝓞 F) F (a : 𝓞 F) := by simp
    rw [h]
    exact v.valuation_le_one _
  | add p q hp hq =>
    rw [map_add]
    exact Valuation.map_add_le _ hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X, map_mul]
    exact mul_le_one' hp (hz i)

private theorem fin_111 {F : Type} [Field F] [NumberField F] {x : F}
    (hx : x ≠ 0) : {v : HeightOneSpectrum (𝓞 F) | v.valuation F x < 1}.Finite := by
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (𝓞 F) x
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hx
  have hs0 : algebraMap (𝓞 F) F s ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
  have hI : Ideal.span {a} ≠ 0 := by
    rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  refine (Ideal.finite_factors hI).subset fun v wed_100 => ?_
  simp only [Set.mem_ofPred_eq] at wed_100 ⊢
  rw [Ideal.dvd_span_singleton, ← v.valuation_lt_one_iff_mem (K := F)]
  have h : v.valuation F (algebraMap (𝓞 F) F a) =
      v.valuation F (algebraMap (𝓞 F) F a / algebraMap (𝓞 F) F s) *
        v.valuation F (algebraMap (𝓞 F) F s) := by
    rw [← map_mul, div_mul_cancel₀ _ hs0]
  rw [h]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (v.valuation_le_one s)) wed_100

private theorem sum_log_norm_le {F : Type} [Field F] [NumberField F] {n : ℕ} (hn : n ≠ 0)
    (s : Finset (HeightOneSpectrum (𝓞 F))) (hs : ∀ v ∈ s, (n : 𝓞 F) ∈ v.asIdeal) :
    ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal) ≤ finrank ℚ F * Real.log n := by
  have hdvd : ∏ v ∈ s, v.asIdeal ∣ Ideal.span {(n : 𝓞 F)} :=
    Finset.prod_dvd_of_coprime (fun v _ w _ hvw => v.isCoprime_of_ne w hvw)
      fun v wed_100 => Ideal.dvd_span_singleton.mpr (hs v wed_100)
  have hle : ∏ v ∈ s, Ideal.absNorm v.asIdeal ≤ n ^ finrank ℚ F := by
    have h := map_dvd Ideal.absNorm hdvd
    rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at h
    exact Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero hn) _) h
  have hpos : ∀ v ∈ s, (0 : ℝ) < Ideal.absNorm v.asIdeal := fun v _ => by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
  calc ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal)
      = Real.log (∏ v ∈ s, (Ideal.absNorm v.asIdeal : ℝ)) :=
        (Real.log_prod fun v wed_100 => (hpos v wed_100).ne').symm
    _ ≤ Real.log ((n : ℝ) ^ finrank ℚ F) :=
        Real.log_le_log (Finset.prod_pos hpos) (by exact_mod_cast hle)
    _ = finrank ℚ F * Real.log n := Real.log_pow _ _

private def projective_integrality_at (d : V.PrimitiveElementDerivationData D) {F : Type} [Field F] [NumberField F] [Algebra k F]
    (y : Fin (V.M + 1) → F) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∀ j, ∃ b, v.valuation F (aeval (integral_parameter_coordinate V.M d.θ y) (d.g j)) <
    v.valuation F (integral_parameter_coordinate V.M d.θ y b) ^ d.deg j

private theorem valuation_unit_comparison (d : V.PrimitiveElementDerivationData D) {R L : ℕ} (h_loc_8440 : normalized_moment_condition d R L)
    {F : Type} [Field F] [NumberField F] [Algebra k F] {y : Fin (V.M + 1) → F} (hy : y ≠ 0)
    (v : HeightOneSpectrum (𝓞 F)) (hR : v.valuation F (R : F) = 1) (wed_100 : projective_integrality_at d y v) :
    V.local_projective_condition D y v := by
  obtain ⟨b, -, hb⟩ :=
    Finset.exists_max_image Finset.univ (fun i => v.valuation F (y i)) Finset.univ_nonempty
  have hb' : ∀ i, v.valuation F (y i) ≤ v.valuation F (y b) := fun i => hb i (Finset.mem_univ _)
  have hyb : y b ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    intro h0
    have h := hb' i
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h
    exact hi h
  have h_loc_21974 : v.valuation F (y b) ≠ 0 := (Valuation.ne_zero_iff _).mpr hyb
  have hθ : v.valuation F (algebraMap k F (d.θ : k)) ≤ 1 :=
    v.valuation_le_one (RingOfIntegers.mapRingHom (algebraMap k F) d.θ)
  have h_loc_8607 : ∀ j, v.valuation F (integral_parameter_coordinate V.M d.θ y j) ≤ v.valuation F (y b) := by
    intro j
    simp only [integral_parameter_coordinate, map_mul, map_pow]
    calc _ ≤ v.valuation F (y b) * 1 := mul_le_mul' (hb' _) (pow_le_one' hθ _)
      _ = _ := mul_one _
  set z : Fin (V.M + 1) → F := fun i => y i / y b with hz
  have hzy : integral_parameter_coordinate V.M d.θ y = fun j => y b * integral_parameter_coordinate V.M d.θ z j := by
    funext j
    simp only [integral_parameter_coordinate, hz]
    field_simp
  have h_le_6314 : ∀ j, v.valuation F (integral_parameter_coordinate V.M d.θ z j) ≤ 1 := by
    intro j
    refine le_one_of_mul_le_self h_loc_21974 ?_
    rw [← map_mul]
    have h := h_loc_8607 j
    rw [hzy] at h
    exact h
  intro G hG
  obtain ⟨e, he⟩ := hG.1
  obtain ⟨g, hg, h_mem_12, hgy⟩ := h_loc_8440 G e he hG b
  obtain ⟨A, hA⟩ := Ideal.mem_span_range_iff_exists_fun.mp (d.span g (e + L) hg h_mem_12)
  refine ⟨b, hyb, hb', ?_⟩
  have com_102 : aeval (integral_parameter_coordinate V.M d.θ z) g = R * aeval z (G.map (algebraMap (𝓞 k) k)) := by
    have hzb : z b = 1 := div_self hyb
    rw [hgy F z, hzb, one_pow, mul_one]
  have h_loc_18716 : v.valuation F (aeval (integral_parameter_coordinate V.M d.θ z) g) < 1 := by
    rw [← hA, map_sum]
    refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
    rw [map_mul, map_mul]
    have h_loc_3229 := valuation_aeval_map_le_one v (A j) h_le_6314
    have h_ne_zero_181 : v.valuation F (aeval (integral_parameter_coordinate V.M d.θ z) (d.g j)) < 1 := by
      obtain ⟨b', h_arg_14779⟩ := wed_100 j
      rw [hzy, aeval_scaled_algebra_map_of_homogeneous (d.homogeneous j), map_mul, map_pow] at h_arg_14779
      have ten_101 : v.valuation F (y b * integral_parameter_coordinate V.M d.θ z b') ^ d.deg j ≤
          v.valuation F (y b) ^ d.deg j := by
        refine pow_le_pow_left' ?_ _
        have h := h_loc_8607 b'
        rw [hzy] at h
        exact h
      exact lt_one_of_mul_lt (lt_of_lt_of_le h_arg_14779 ten_101)
    calc _ ≤ 1 * v.valuation F (aeval (integral_parameter_coordinate V.M d.θ z) (d.g j)) := mul_le_mul_left h_loc_3229 _
      _ < 1 := by rwa [one_mul]
  rw [com_102, map_mul, hR, one_mul] at h_loc_18716
  exact h_loc_18716

private theorem finite_place_valuation_nat_cast_le_one {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) : v.valuation F (n : F) ≤ 1 := by
  simpa using v.valuation_le_one (n : 𝓞 F)

private theorem homogeneous_integral_representation (d : V.PrimitiveElementDerivationData D) {R L : ℕ} (hlo_118 : 0 < R)
    (h_loc_8440 : normalized_moment_condition d R L) {F : Type} [Field F] [NumberField F] [Algebra k F]
    (y : Fin (V.M + 1) → F) (hH : ∃ (H : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ),
      H.IsHomogeneous e ∧ V.mem_witt_ideal_saturation D H ∧ aeval y (H.map (algebraMap (𝓞 k) k)) ≠ 0)
    (hy : y ≠ 0) :
    (finrank ℚ k : ℝ) * d.unit_torsion_decomposition.projective_height_1 (integral_parameter_coordinate V.M d.θ y) ≤
      V.ideal_sheaf_height D y + finrank ℚ k * Real.log R := by
  classical
  obtain ⟨G, e, h_loc_10555, h_loc_9608, h_loc_7876⟩ := hH
  set f : HeightOneSpectrum (𝓞 F) → ℝ := fun v => Real.log (Ideal.absNorm v.asIdeal)
  set GermExpressionBound := {v : HeightOneSpectrum (𝓞 F) | projective_integrality_at d y v}
  set model_pair_subobject := {v : HeightOneSpectrum (𝓞 F) | V.local_projective_condition D y v}
  set RootCorootAxioms := {v : HeightOneSpectrum (𝓞 F) | (R : 𝓞 F) ∈ v.asIdeal}
  have h_finite_72 : RootCorootAxioms.Finite := by
    have hI : Ideal.span {(R : 𝓞 F)} ≠ 0 := by
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
      exact_mod_cast hlo_118.ne'
    exact (Ideal.finite_factors hI).subset fun v wed_100 => Ideal.dvd_span_singleton.mpr wed_100
  have h_finite_132 : model_pair_subobject.Finite := by
    have hsub : model_pair_subobject ⊆ ⋃ b ∈ {b | y b ≠ 0}, {v : HeightOneSpectrum (𝓞 F) |
        v.valuation F (aeval (fun i => y i / y b) (G.map (algebraMap (𝓞 k) k))) < 1} := by
      intro v wed_100
      obtain ⟨b, hb, -, hlt⟩ := wed_100 G h_loc_9608
      exact Set.mem_biUnion (x := b) hb hlt
    refine Set.Finite.subset (Set.Finite.biUnion (Set.toFinite _) fun b hb => ?_) hsub
    refine fin_111 fun h0 => h_loc_7876 ?_
    have hb' : y b ≠ 0 := hb
    have h := aeval_scaled_algebra_map_of_homogeneous (h_loc_10555.map (algebraMap (𝓞 k) k)) (y b)
      (fun i => y i / y b)
    have h_loc_24996 : (fun i => y b * (y i / y b)) = y := funext fun i => by field_simp
    rw [h_loc_24996] at h
    rw [h, h0, mul_zero]
  have hsub : GermExpressionBound ⊆ model_pair_subobject ∪ RootCorootAxioms := fun v wed_100 => by
    by_cases h : (R : 𝓞 F) ∈ v.asIdeal
    · exact Or.inr h
    · refine Or.inl (valuation_unit_comparison d h_loc_8440 hy v ?_ wed_100)
      refine le_antisymm (finite_place_valuation_nat_cast_le_one v _) (not_lt.mp fun hlt => h ?_)
      rw [← v.valuation_lt_one_iff_mem (K := F)]
      simpa using hlt
  have h_finite_99 : GermExpressionBound.Finite := (h_finite_132.union h_finite_72).subset hsub
  have h_loc_7251 : d.unit_torsion_decomposition.projective_height_1 (integral_parameter_coordinate V.M d.θ y) =
      (∑ v ∈ h_finite_99.toFinset, f v) / finrank ℚ F := by
    rw [← finsum_mem_eq_finite_toFinset_sum f h_finite_99]
    rfl
  have h_loc_18314 : V.ideal_sheaf_height D y = (∑ v ∈ h_finite_132.toFinset, f v) / finrank k F := by
    rw [← finsum_mem_eq_finite_toFinset_sum f h_finite_132]
    rfl
  have hnn : ∀ v, 0 ≤ f v := fun v => Real.log_natCast_nonneg _
  have hsum : ∑ v ∈ h_finite_99.toFinset, f v ≤
      ∑ v ∈ h_finite_132.toFinset, f v + finrank ℚ F * Real.log R := by
    have h1 : ∑ v ∈ h_finite_99.toFinset, f v ≤ ∑ v ∈ h_finite_132.toFinset ∪ h_finite_72.toFinset, f v := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun v wed_100 => ?_) fun v _ _ => hnn v
      rw [Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
      exact hsub ((Set.Finite.mem_toFinset h_finite_99).mp wed_100)
    have h2 := Finset.sum_union_inter (s₁ := h_finite_132.toFinset) (s₂ := h_finite_72.toFinset) (f := f)
    have h3 : 0 ≤ ∑ v ∈ h_finite_132.toFinset ∩ h_finite_72.toFinset, f v :=
      Finset.sum_nonneg fun v _ => hnn v
    have h4 : ∑ v ∈ h_finite_72.toFinset, f v ≤ finrank ℚ F * Real.log R :=
      sum_log_norm_le hlo_118.ne' _ fun v wed_100 => (Set.Finite.mem_toFinset h_finite_72).mp wed_100
    linarith
  rw [h_loc_7251, h_loc_18314]
  have h_loc_4649 : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ k F).symm
  have hk : (0 : ℝ) < finrank ℚ k := by exact_mod_cast Module.finrank_pos
  have hF : (0 : ℝ) < finrank k F := by exact_mod_cast Module.finrank_pos
  rw [h_loc_4649] at hsum ⊢
  rw [mul_div_assoc', mul_div_mul_left _ _ hk.ne', div_add' _ _ _ hF.ne',
    div_le_div_iff_of_pos_right hF]
  nlinarith

private lemma reindex_augmented_coordinates {F : Type} [Field F] [Algebra k F]
    (M : ℕ) (θ : 𝓞 k) (y : Fin (M + 1) → F) :
    integral_parameter_coordinate M θ y =
      (fun a : Fin (M + 1) × Fin 2 ↦
          y a.1 * (fun e : Fin 2 ↦ algebraMap k F (θ : k) ^ e.val) a.2) ∘
        fun j : Fin (2 * M + 1 + 1) ↦
          ((⟨j / 2, by have := j.isLt; omega⟩ : Fin (M + 1)), (⟨j % 2, by omega⟩ : Fin 2)) :=
  rfl

private lemma power_pair_ne_zero {F : Type} [Field F] (t : F) :
    (fun e : Fin 2 ↦ t ^ e.val) ≠ 0 := fun h ↦ by
  simpa using congrFun h 0

private lemma log_height_power_pair {F : Type} [Field F] [AdmissibleAbsValues F] (t : F) :
    logHeight (fun e : Fin 2 ↦ t ^ e.val) = logHeight₁ t := by
  rw [logHeight₁_eq_logHeight, logHeight_swap]
  congr 1
  funext e
  fin_cases e <;> simp

omit [NumberField k] in
private lemma finite_place_algebra_map_integer_le_one_1 {F : Type} [Field F]
    [NumberField F] [Algebra k F] (x : 𝓞 k) (w : FinitePlace F) :
    w (algebraMap k F (x : k)) ≤ 1 := by
  have h := FinitePlace.norm_le_one F (FinitePlace.maximalIdeal w) (algebraMap (𝓞 k) (𝓞 F) x)
  rwa [FinitePlace.norm_embedding_eq] at h

private lemma embedding_log_height_bound {F : Type} [Field F]
    [NumberField F] [Algebra k F] (x : 𝓞 k) :
    logHeight₁ (algebraMap k F (x : k)) ≤
      finrank ℚ F * ∑ v : InfinitePlace k, Real.posLog (v (x : k)) := by
  rw [NumberField.logHeight₁_eq]
  have hfin : ∑ᶠ w : FinitePlace F, Real.posLog (w (algebraMap k F (x : k))) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun w ↦ (Real.posLog_eq_zero_iff _).2 ?_
    rw [abs_of_nonneg (apply_nonneg _ _)]
    exact finite_place_algebra_map_integer_le_one_1 x w
  rw [hfin, add_zero]
  have h_loc_2456 : (finrank ℚ F : ℝ) = ∑ w : InfinitePlace F, (w.mult : ℝ) := by
    exact_mod_cast (InfinitePlace.sum_mult_eq (K := F)).symm
  rw [h_loc_2456, Finset.sum_mul]
  refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [← InfinitePlace.comap_apply w (algebraMap k F)]
  exact Finset.single_le_sum (f := fun v : InfinitePlace k ↦ Real.posLog (v (x : k)))
    (fun _ _ ↦ Real.posLog_nonneg) (Finset.mem_univ _)

private lemma sum_finite_pos_log_le_height (x : k) :
    ∑ v : InfinitePlace k, Real.posLog (v x) ≤ logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have hfin : 0 ≤ ∑ᶠ w : FinitePlace k, Real.posLog (w x) :=
    finsum_nonneg fun _ ↦ Real.posLog_nonneg
  have hinf : ∑ v : InfinitePlace k, Real.posLog (v x) ≤
      ∑ v : InfinitePlace k, (v.mult : ℝ) * Real.posLog (v x) :=
    Finset.sum_le_sum fun v _ ↦ le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  linarith

private theorem augmented_height_bound (θ : 𝓞 k) {F : Type} [Field F] [NumberField F]
    [Algebra k F] (M : ℕ) (y : Fin (M + 1) → F) (hy : y ≠ 0) :
    logHeight (integral_parameter_coordinate M θ y) ≤ logHeight y +
      (finrank ℚ k * ∑ v : InfinitePlace k, Real.posLog (v (θ : k))) * finrank k F := by
  calc logHeight (integral_parameter_coordinate M θ y)
      ≤ logHeight fun a : Fin (M + 1) × Fin 2 ↦
          y a.1 * (fun e : Fin 2 ↦ algebraMap k F (θ : k) ^ e.val) a.2 := by
        rw [reindex_augmented_coordinates]
        exact logHeight_comp_le _ _
    _ = logHeight y + logHeight₁ (algebraMap k F (θ : k)) := by
        rw [logHeight_fun_mul_eq hy (power_pair_ne_zero _), log_height_power_pair]
    _ ≤ logHeight y + finrank ℚ F * ∑ v : InfinitePlace k, Real.posLog (v (θ : k)) :=
        add_le_add le_rfl (embedding_log_height_bound θ)
    _ = _ := by
        rw [← Module.finrank_mul_finrank ℚ k F, Nat.cast_mul]
        ring

theorem dedekind_intermediate_field_property : intermediate_field_height_bound_of_lift := by
  intro G G' hGG' hgen g k _ _ V D d h_loc_16384 F _ _ _ y hH hy
  obtain ⟨exists_weighted_homogeneous_monic_relation, -, h_loc_19600, R, hlo_118, h_loc_14013, -, h_mem_1190⟩ := hgen g k d.θ d.theta_ne_zero d.adjoin_theta_eq_top h_loc_16384
  have hC : ((g * G g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast mul_le_lift_1 hGG' g
  have h_le_2070 : (finrank ℚ k : ℝ) ≤ g := by exact_mod_cast exists_weighted_homogeneous_monic_relation
  have hg0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  push_cast at hC
  obtain ⟨L, h_loc_8440⟩ := exists_degree_bound_of_adjoin d h_mem_1190
  constructor
  · have h1 := homogeneous_integral_representation d hlo_118 h_loc_8440 y hH hy
    have exh_100 : Real.log R ≤ G g :=
      (Real.log_le_self (Nat.cast_nonneg _)).trans (by exact_mod_cast h_loc_14013)
    have hle_124 : 0 ≤ Real.log R := Real.log_natCast_nonneg R
    have h2 : (finrank ℚ k : ℝ) * Real.log R ≤ g * G g :=
      mul_le_mul h_le_2070 exh_100 hle_124 (Nat.cast_nonneg _)
    linarith
  · have h1 := augmented_height_bound d.θ V.M y hy
    have hs0 : 0 ≤ ∑ v : InfinitePlace k, Real.posLog (v (d.θ : k)) :=
      Finset.sum_nonneg fun _ _ ↦ Real.posLog_nonneg
    have hs : ∑ v : InfinitePlace k, Real.posLog (v (d.θ : k)) ≤ G g :=
      (sum_finite_pos_log_le_height _).trans h_loc_19600
    have h2 : (finrank ℚ k : ℝ) * ∑ v : InfinitePlace k, Real.posLog (v (d.θ : k)) ≤ G' g :=
      (mul_le_mul h_le_2070 hs hs0 (Nat.cast_nonneg _)).trans hC
    have hF : (0 : ℝ) ≤ finrank k F := Nat.cast_nonneg _
    nlinarith

end w_arith.V.SchemeSetting_1
