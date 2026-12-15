import P.EtaleSolution_M04379

noncomputable section
namespace w_arith.RelativeForm_1
open Polynomial w_arith.One w_arith.AllDegreesForm_1

namespace fiber_absolute_height_condition

def power_series_to_dual_number (L : Type) [CommRing L] : PowerSeries L →+* DualNumber L where
  toFun f := TrivSqZeroExt.inl (PowerSeries.coeff 0 f) + TrivSqZeroExt.inr (PowerSeries.coeff 1 f)
  map_one' := by ext <;> simp
  map_mul' f g := by
    ext <;> simp [PowerSeries.coeff_one_mul, MulOpposite.smul_eq_mul_unop]
    ring
  map_zero' := by ext <;> simp
  map_add' f g := by ext <;> simp

theorem dual_number_eval_eq_first_two_coeffs {L : Type} [CommRing L] (f : PowerSeries L) :
    power_series_to_dual_number L f = TrivSqZeroExt.inl (PowerSeries.coeff 0 f) +
      DualNumber.eps * TrivSqZeroExt.inl (PowerSeries.coeff 1 f) := by
  ext <;> simp [power_series_to_dual_number]

theorem prod_linear_perturbation_eq_sub_sum {S ι : Type} [CommRing S] [DecidableEq ι] (e : S) (he : e * e = 0)
    (a b : ι → S)
    (s : Finset ι) :
    ∏ i ∈ s, (X - C (a i + e * b i)) =
      ∏ i ∈ s, (X - C (a i)) - C e * ∑ i ∈ s, C (b i) * ∏ j ∈ s.erase i, (X - C (a j)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have h_mem_588 : ∀ i ∈ s, C (b i) * ∏ j ∈ (insert k s).erase i, (X - C (a j)) =
        (X - C (a k)) * (C (b i) * ∏ j ∈ s.erase i, (X - C (a j))) := by
      intro i hi
      have hik : i ≠ k := fun h => hk (h ▸ hi)
      rw [Finset.erase_insert_of_ne hik.symm,
          Finset.prod_insert (fun h => hk (Finset.mem_of_mem_erase h))]
      ring
    have hC : C e * C e = (0 : S[X]) := by rw [← C_mul, he, C_0]
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.sum_insert hk, ih,
        Finset.erase_insert hk,
      Finset.sum_congr rfl h_mem_588, ← Finset.mul_sum, C_add, C_mul]
    linear_combination (C (b k) * ∑ i ∈ s, C (b i) * ∏ j ∈ s.erase i, (X - C (a j))) * hC

theorem power_series_lift_of_rational_coordinates {k L : Type} [Field k] [Field L] [Algebra k L] {d : ℕ} (u : Fin d → k)
    (γ : Fin d → PowerSeries k) (hγ : ∀ l, PowerSeries.coeff 1 (γ l) = u l)
    (η : Fin d → PowerSeries L)
    (x z : Fin d → L) (hx : ∀ i, PowerSeries.coeff 0 (η i) = x i)
    (hz : ∀ i, PowerSeries.coeff 1 (η i) = z i)
    (h : polynomial_of_tuple (fun l => PowerSeries.map (algebraMap k L) (γ l)) = ∏ i, (X - C (η i)))
    (l : Fin d) :
    algebraMap k L (u l) = -(∑ i, C (z i) * ∏ j ∈ Finset.univ.erase i, (X - C (x j))).coeff l := by
  have h2 := congrArg (fun P => ((P.map (power_series_to_dual_number L)).coeff l).snd) h
  have hR : (∏ i, (X - C (η i))).map (power_series_to_dual_number L) =
      (∏ i, (X - C (x i))).map (TrivSqZeroExt.inlHom L L) - C DualNumber.eps *
        (∑ i, C (z i) * ∏ j ∈ Finset.univ.erase i, (X - C (x j))).map
            (TrivSqZeroExt.inlHom L L) := by
    simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, dual_number_eval_eq_first_two_coeffs, hx, hz]
    rw [prod_linear_perturbation_eq_sub_sum _ DualNumber.eps_mul_eps]
    simp [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_prod]
  have hL : (((polynomial_of_tuple (fun l => PowerSeries.map (algebraMap k L) (γ l))).map
      (power_series_to_dual_number L)).coeff l).snd =
      algebraMap k L (u l) := by
    simp only [polynomial_of_tuple, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum,
        Polynomial.map_mul,
      map_C, coeff_add, coeff_X_pow, Polynomial.finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj]
    simp [l.isLt.ne, power_series_to_dual_number, hγ, Algebra.smul_def, TrivSqZeroExt.algebraMap_eq_inl]
  simp only [hR, hL] at h2
  rw [h2]
  simp [coeff_sub, coeff_C_mul, coeff_map, TrivSqZeroExt.fst_sum]

theorem embedding_independence_of_archimedean_bound (hA : archimedean_absolute_value_bound) {k F L : Type} [Field k] [NumberField k] [Field F]
    [NumberField F]
    [Algebra k F] [Field L] [CharZero L] [IsAlgClosed L] [Algebra k L] {d s : ℕ} (x₀ : F)
    (σ : Fin d ≃ (F →ₐ[k] L)) (v : Matrix (Fin s) (Fin d) k) (hd : Module.finrank k F = d)
    (wed_100 : LinearIndependent k v.row) (h_exists_154 : ∀ b, ∃ γ, matrix_orbit_condition (projective_coefficient_polynomial k d x₀) (v b) γ) :
    LinearIndependent k (fun b => finsum_over_fiber_eq_base_add_ite x₀ (v b)) := by
  have local_valuation_transfer_of_variable_family : ∀ b l, algebraMap k L (v b l) = -(∑ i, C (σ i (finsum_over_fiber_eq_base_add_ite x₀ (v b))) *
      ∏ j ∈ Finset.univ.erase i, (X - C (σ j x₀))).coeff l := by
    intro b l
    obtain ⟨γ, hγ⟩ := h_exists_154 b
    obtain ⟨η, hη, complex_coordinates⟩ := hA k F L d x₀ σ (v b) γ hd hγ
    exact power_series_lift_of_rational_coordinates (v b) γ (fun l => (hγ.1 l).2) η _ _ (fun i => (complex_coordinates i).1)
        (fun i => (complex_coordinates i).2) hη l
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hσ : ∀ i, ∑ b, algebraMap k L (g b) * σ i (finsum_over_fiber_eq_base_add_ite x₀ (v b)) = 0 := by
    intro i
    have := congrArg (σ i) hg
    simpa [map_sum, map_smul, Algebra.smul_def] using this
  have height_bihomogeneous_le : ∑ b, g b • v.row b = 0 := by
    funext l
    have hl : algebraMap k L (∑ b, g b * v b l) = 0 := by
      simp_rw [map_sum, map_mul, local_valuation_transfer_of_variable_family]
      calc ∑ b, algebraMap k L (g b) * -(∑ i, C (σ i (finsum_over_fiber_eq_base_add_ite x₀ (v b))) *
            ∏ j ∈ Finset.univ.erase i, (X - C (σ j x₀))).coeff l
          = -∑ i, (∑ b, algebraMap k L (g b) * σ i (finsum_over_fiber_eq_base_add_ite x₀ (v b))) *
              (∏ j ∈ Finset.univ.erase i, (X - C (σ j x₀))).coeff l := by
            simp only [Polynomial.finsetSum_coeff, coeff_C_mul, Finset.mul_sum, Finset.sum_mul,
                mul_neg,
              Finset.sum_neg_distrib, mul_assoc]
            rw [Finset.sum_comm]
        _ = 0 := by simp [hσ]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact (map_eq_zero_iff (algebraMap k L) (algebraMap k L).injective).mp hl
  exact Fintype.linearIndependent_iff.mp wed_100 g height_bihomogeneous_le

theorem linear_independent_embeddings_on_basis {k F L : Type} [Field k] [Field F] [Algebra k F] [Field L]
    [Algebra k L]
    {d : ℕ} (σ : Fin d ≃ (F →ₐ[k] L)) (hd : Module.finrank k F = d) {T : Type} [Fintype T]
    (B : Module.Basis T k F) : LinearIndependent L (Matrix.of fun t i => σ i (B t)).row := by
  set N : Matrix T (Fin d) L := Matrix.of fun t i => σ i (B t)
  have hD : LinearIndependent L (fun i => ((σ i : F →ₐ[k] L) : F → L)) :=
    (linearIndependent_monoidHom F L).comp (fun i => ((σ i).toRingHom.toMonoidHom : F →* L))
      (fun i j hij => σ.injective (AlgHom.ext fun x => DFunLike.congr_fun hij x))
  have hcols : LinearIndependent L N.col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine Fintype.linearIndependent_iff.mp hD c ?_
    have coefficient_linear_map_3 : (∑ i, c i • (σ i).toLinearMap : F →ₗ[k] L) = 0 := B.ext fun t => by
      simpa [N, Matrix.col] using congrFun hc t
    funext x
    simpa using LinearMap.congr_fun coefficient_linear_map_3 x
  have hrank : N.rank = d := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hcols, Fintype.card_fin]
  rw [linearIndependent_iff_card_eq_finrank_span, (Module.finrank_eq_card_basis B).symm.trans hd]
  show d = Module.finrank L (Submodule.span L (Set.range N.row))
  rw [← Matrix.rank_eq_finrank_span_row, hrank]

theorem arithmetic_scale_derivation_bound {k F L : Type} [Field k] [Field F] [Algebra k F]
    [FiniteDimensional k F] [Field L]
    [Algebra k L] {d s : ℕ} (σ : Fin d ≃ (F →ₐ[k] L)) (hd : Module.finrank k F = d) (y : Fin s → F)
    (hy : LinearIndependent k y) : LinearIndependent L (Matrix.of fun b i => σ i (y b)).row := by
  have hs := hy.linearIndepOn_id
  let B := Module.Basis.extend hs
  have : Fintype (hs.extend (Set.subset_univ _)) := Fintype.ofFinite _
  have h := linear_independent_embeddings_on_basis σ hd B
  have hsub : ∀ b, y b ∈ hs.extend (Set.subset_univ _) :=
      fun b => Module.Basis.subset_extend hs ⟨b, rfl⟩
  have := h.comp (fun b => ⟨y b, hsub b⟩) (fun b b' h_ne_zero_1195 => hy.injective (congrArg Subtype.val h_ne_zero_1195))
  convert this using 1
  funext b i
  simp only [B, Module.Basis.coe_extend]
  rfl

theorem exi_129 {L : Type} [Field L] {s : ℕ} {n : Type} [Fintype n]
    (M : Matrix (Fin s) n L)
    (hM : LinearIndependent L M.row) : ∃ A : Fin s → n,
        (Matrix.of fun b a => M b (A a)).det ≠ 0 := by
  have hrank : Module.finrank L (Submodule.span L (Set.range M.col)) = s := by
    rw [← Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_row,
        finrank_span_eq_card hM,
      Fintype.card_fin]
  have htop : Submodule.span L (Set.range M.col) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hrank, Module.finrank_fin_fun])
  obtain ⟨κ, a, ha, hlo_136, hli⟩ := exists_linearIndependent' L M.col
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = s := by
    have := finrank_span_eq_card hli
    rw [hlo_136, htop, finrank_top, Module.finrank_fin_fun] at this
    exact this.symm
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨a ∘ e.symm, ?_⟩
  have hcols : LinearIndependent L (Matrix.of fun b j => M b ((a ∘ e.symm) j)).col :=
    hli.comp e.symm e.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_cols_iff_isUnit.mp hcols)).ne_zero

theorem fiber_sum_linear_combination_1 {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    {d : ℕ} (x₀ : F) {ι : Type}
    [Fintype ι] (c : ι → k) (w : ι → Fin d → k) :
    finsum_over_fiber_eq_base_add_ite x₀ (∑ b, c b • w b) = ∑ b, algebraMap k F (c b) * finsum_over_fiber_eq_base_add_ite x₀ (w b) := by
  have key : ∀ μ : ℕ, aeval x₀ (hasseDeriv μ (∑ i : Fin d, C ((∑ b, c b • w b) i) * X ^ (i : ℕ))) =
      ∑ b, algebraMap k F (c b) * aeval x₀
          (hasseDeriv μ (∑ i : Fin d, C (w b i) * X ^ (i : ℕ))) := by
    intro μ
    have hsum : (∑ i : Fin d, C ((∑ b, c b • w b) i) * X ^ (i : ℕ)) =
        ∑ b, c b • ∑ i : Fin d, C (w b i) * X ^ (i : ℕ) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, C_mul, Finset.smul_sum,
          smul_eq_C_mul,
        Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    rw [hsum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [LinearMap.map_smul, map_smul, Algebra.smul_def]
  simp only [finsum_over_fiber_eq_base_add_ite, key]
  simp [Finset.sum_div, neg_div, mul_div_assoc, Finset.sum_neg_distrib]

theorem embedding_matrix_identity {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] [Field L] [Algebra k L]
    {d s : ℕ} (x₀ : F) (ψ : Fin s → F →ₐ[k] L) (C : Matrix (Fin s) (Fin s) k)
    (v : Matrix (Fin s) (Fin d) k) :
    (Matrix.of fun b a => ψ a (finsum_over_fiber_eq_base_add_ite x₀ ((C * v) b))) =
      C.map (algebraMap k L) * Matrix.of fun b a => ψ a (finsum_over_fiber_eq_base_add_ite x₀ (v b)) := by
  ext b a
  have height_bihomogeneous_le : (C * v) b = ∑ b', C b b' • v b' := by
    funext l
    simp [Matrix.mul_apply, Finset.sum_apply]
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, Matrix.map_apply]
  rw [height_bihomogeneous_le, fiber_sum_linear_combination_1 x₀ (fun b' => C b b') (fun b' => v b'), map_sum]
  exact Finset.sum_congr rfl fun b' _ => by rw [map_mul, AlgHom.commutes]

end fiber_absolute_height_condition

open fiber_absolute_height_condition in
theorem absolute_height_condition_holds_5 : fiber_absolute_height_condition := by
  intro hA k F _ _ _ _ _ d s x₀ v hd wed_100 h_exists_154
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ k F
  let σ : Fin d ≃ (F →ₐ[k] AlgebraicClosure F) :=
    (Fintype.equivFinOfCardEq ((AlgHom.card k F (AlgebraicClosure F)).trans hd)).symm
  have hy := embedding_independence_of_archimedean_bound hA x₀ σ v hd wed_100 h_exists_154
  obtain ⟨A, h_ne_zero_861⟩ := exi_129 _ (arithmetic_scale_derivation_bound σ hd _ hy)
  let E := IntermediateField.normalClosure k F (AlgebraicClosure F)
  have : NumberField E := NumberField.of_module_finite k E
  let ψ : Fin s → F →ₐ[k] E := fun a =>
    (σ (A a)).codRestrict E.toSubalgebra fun x => AlgHom.fieldRange_le_normalClosure _ ⟨x, rfl⟩
  refine ⟨E, inferInstance, inferInstance, inferInstance, ψ, ?_, fun C => ?_⟩
  · intro h0
    apply h_ne_zero_861
    have := congrArg (algebraMap E (AlgebraicClosure F)) h0
    rw [RingHom.map_det, map_zero] at this
    convert this using 2
    ext b a
    rfl
  · rw [embedding_matrix_identity, Matrix.det_mul, RingHom.map_det, RingHom.mapMatrix_apply]

end w_arith.RelativeForm_1

end

noncomputable section
namespace w_arith.RelativeForm_1
open NumberField IsDedekindDomain Module

namespace fiber_sum_absolute_value_condition

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

variable (K) in
def contract_prime (w : FinitePlace L) : HeightOneSpectrum (𝓞 K) where
  asIdeal := w.maximalIdeal.asIdeal.under (𝓞 K)
  isPrime := inferInstance
  ne_bot := Ideal.under_ne_bot (𝓞 K) w.maximalIdeal.ne_bot

variable (K) in
def place_of_absolute_value (w : FinitePlace L) : FinitePlace K := FinitePlace.mk (contract_prime K w)

variable (K) in
def finite_place_index_1 (w : FinitePlace L) : ℕ :=
  w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K) * w.maximalIdeal.asIdeal.inertiaDeg (𝓞 K)

instance maximal_ideal_lies_over_contract (w : FinitePlace L) :
    w.maximalIdeal.asIdeal.LiesOver (contract_prime K w).asIdeal := ⟨rfl⟩

theorem finite_place_exponent_pos (w : FinitePlace L) : 0 < finite_place_index_1 K w :=
  Nat.mul_pos (w.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 K))
    (w.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 K))

theorem finite_place_algebra_map (w : FinitePlace L) (x : K) :
    w (algebraMap K L x) = place_of_absolute_value K w x ^ finite_place_index_1 K w := by
  have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap
      (contract_prime K w) w.maximalIdeal x
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.equivHeightOneSpectrum_symm_apply,
    ← FinitePlace.mk_apply, ← FinitePlace.mk_apply, FinitePlace.mk_maximalIdeal] at h
  exact h

theorem restrict_place_eq_iff_ideal_under (w : FinitePlace L) (v : FinitePlace K) :
    place_of_absolute_value K w = v ↔ w.maximalIdeal.asIdeal.under (𝓞 K) = v.maximalIdeal.asIdeal := by
  constructor
  · rintro rfl
    rw [place_of_absolute_value, FinitePlace.maximalIdeal_mk]
    rfl
  · intro h
    rw [← FinitePlace.mk_maximalIdeal v]
    unfold place_of_absolute_value
    congr 1
    ext1
    exact h

theorem primes_over_correspondence (v : FinitePlace K) :
    Set.BijOn (fun w : FinitePlace L => w.maximalIdeal.asIdeal) {w | place_of_absolute_value K w = v}
      (IsDedekindDomain.primesOverFinset v.maximalIdeal.asIdeal (𝓞 L) : Set (Ideal (𝓞 L))) := by
  have hp0 : v.maximalIdeal.asIdeal ≠ ⊥ := v.maximalIdeal.ne_bot
  have : v.maximalIdeal.asIdeal.IsMaximal := v.maximalIdeal.isMaximal
  refine ⟨fun w hw => ?_, fun w₁ _ w₂ _ h => ?_, fun P hP => ?_⟩
  · rw [Finset.mem_coe, IsDedekindDomain.mem_primesOverFinset_iff hp0]
    exact ⟨w.maximalIdeal.isPrime, ⟨((restrict_place_eq_iff_ideal_under w v).1 hw).symm⟩⟩
  · exact FinitePlace.maximalIdeal_injective (HeightOneSpectrum.ext h)
  · rw [Finset.mem_coe, IsDedekindDomain.mem_primesOverFinset_iff hp0] at hP
    obtain ⟨hPp, hPl⟩ := hP
    have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P
    refine ⟨FinitePlace.mk ⟨P, hPp, hP0⟩, ?_, ?_⟩
    · change place_of_absolute_value K _ = v
      rw [restrict_place_eq_iff_ideal_under, FinitePlace.maximalIdeal_mk]
      exact hPl.over.symm
    · simp only [FinitePlace.maximalIdeal_mk]

theorem finite_set_of_finite_places_above (v : FinitePlace K) :
    {w : FinitePlace L | place_of_absolute_value K w = v}.Finite :=
  Set.Finite.of_finite_image ((Finset.finite_toSet _).subset
      (primes_over_correspondence v).mapsTo.image_subset)
    (primes_over_correspondence v).injOn

theorem sum_finite_place_exponents (v : FinitePlace K) :
    ∑ w ∈ (finite_set_of_finite_places_above (L := L) v).toFinset, finite_place_index_1 K w = finrank K L := by
  set p := v.maximalIdeal.asIdeal with hp
  have hp0 : p ≠ ⊥ := v.maximalIdeal.ne_bot
  have : p.IsMaximal := v.maximalIdeal.isMaximal
  have hsum : ∑ P ∈ IsDedekindDomain.primesOverFinset p (𝓞 L),
      P.ramificationIdx (𝓞 K) * P.inertiaDeg (𝓞 K) = finrank K L := by
    rw [Finset.sum_subtype _ (fun P => IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 L)),
      Ideal.sum_ramification_inertia_eq_finrank, IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]
  rw [← finsum_mem_eq_finite_toFinset_sum,
    finsum_mem_eq_of_bijOn (f := finite_place_index_1 K)
        (g := fun P : Ideal (𝓞 L) => P.ramificationIdx (𝓞 K) * P.inertiaDeg (𝓞 K)) _
      (primes_over_correspondence v) (fun _ _ => rfl), finsum_mem_coe_finset, hsum]

omit [NumberField K] [NumberField L] in
theorem comap_eq_iff_lies_over (w : InfinitePlace L) (v : InfinitePlace K) :
    w.comap (algebraMap K L) = v ↔ w.LiesOver v := by
  constructor
  · rintro rfl
    exact ⟨by ext; rfl⟩
  · intro h
    exact InfinitePlace.LiesOver.comap_eq w v

theorem finsum_const_eq_ncard_mul {α : Type} [Finite α] (s : Set α) (c : ℝ) : ∑ᶠ w ∈ s, c =
    s.ncard * c := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ s.toFinite, Finset.sum_const, nsmul_eq_mul,
    Set.ncard_eq_toFinset_card s s.toFinite]

theorem finsum_mult_over (v : InfinitePlace K) :
    ∑ᶠ (w : InfinitePlace L) (_ : w.comap (algebraMap K L) = v), (w.mult : ℝ) =
        finrank K L * v.mult := by
  have hs : {w : InfinitePlace L | w.comap (algebraMap K L) = v} =
      InfinitePlace.ramifiedPlacesOver L v ∪ InfinitePlace.unramifiedPlacesOver L v := by
    rw [InfinitePlace.union_ramifiedPlacesOver_unramifiedPlacesOver]
    ext w
    exact comap_eq_iff_lies_over w v
  have h_loc_2301 : ∀ w ∈ InfinitePlace.ramifiedPlacesOver L v, (w.mult : ℝ) = 2 := by
    intro w hw
    rw [InfinitePlace.IsComplex.mult_eq_two (InfinitePlace.isRamified_iff.1 hw.2).1]
    norm_num
  have hunr : ∀ w ∈ InfinitePlace.unramifiedPlacesOver L v, (w.mult : ℝ) = v.mult := by
    intro w hw
    have := hw.1
    rw [← hw.2.eq, InfinitePlace.LiesOver.comap_eq w v]
  have key := InfinitePlace.unramifedPlacesOver_ncard_add_eq_finrank L v
  change ∑ᶠ w ∈ {w : InfinitePlace L | w.comap (algebraMap K L) = v}, (w.mult : ℝ) = _
  rw [hs, finsum_mem_union (InfinitePlace.disjoint_ramifiedPlacesOver_unramifiedPlacesOver L v)
      (Set.toFinite _) (Set.toFinite _), finsum_mem_congr rfl h_loc_2301, finsum_mem_congr rfl hunr,
    finsum_const_eq_ncard_mul, finsum_const_eq_ncard_mul]
  rcases v.isReal_or_isComplex with wed_100 | wed_100
  · have hk : (finrank K L : ℝ) = (InfinitePlace.unramifiedPlacesOver L v).ncard +
        2 * (InfinitePlace.ramifiedPlacesOver L v).ncard := by
      rw [← key]; push_cast; ring
    rw [wed_100.mult_eq_one, hk]
    push_cast
    ring
  · have h0 : InfinitePlace.ramifiedPlacesOver L v = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun w hw => ?_
      have := hw.1
      exact InfinitePlace.not_isReal_iff_isComplex.2 wed_100
        (InfinitePlace.IsRamified.liesOver_isReal_under w v hw.2)
    have hk : (finrank K L : ℝ) = (InfinitePlace.unramifiedPlacesOver L v).ncard := by
      rw [← key, h0]; simp
    rw [h0, wed_100.mult_eq_two, hk]
    simp

theorem sum_mult_comap (f : InfinitePlace K → ℝ) :
    ∑ W : InfinitePlace L, (W.mult : ℝ) * f (W.comap (algebraMap K L)) =
      finrank K L * ∑ w : InfinitePlace K, (w.mult : ℝ) * f w := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun W : InfinitePlace L => W.comap (algebraMap K L)),
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hc : ∀ W ∈ Finset.univ.filter (fun W : InfinitePlace L => W.comap (algebraMap K L) = w),
      (W.mult : ℝ) * f (W.comap (algebraMap K L)) = W.mult * f w := fun W hW => by
    rw [(Finset.mem_filter.mp hW).2]
  rw [Finset.sum_congr rfl hc, ← Finset.sum_mul,
    ← finsum_cond_eq_sum_of_cond_iff (fun W : InfinitePlace L => (W.mult : ℝ))
      (p := fun W => W.comap (algebraMap K L) = w) (fun _ => by simp), finsum_mult_over]
  ring

end fiber_sum_absolute_value_condition

open fiber_sum_absolute_value_condition in
theorem number_field_absolute_value_condition_holds_1 : fiber_sum_absolute_value_condition := by
  intro K L _ _ _ _ ι
  let _ : Algebra K L := ι.toAlgebra
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast (algebraMap ℚ L) q, eq_ratCast (algebraMap ℚ K) q, map_ratCast]
  have h_loc_3154 : finrank ℚ K * finrank K L = finrank ℚ L := finrank_mul_finrank ℚ K L
  refine ⟨⟨place_of_absolute_value K, finite_place_index_1 K, fun W => ⟨finite_place_exponent_pos W, finite_place_algebra_map W⟩, fun w => ?_⟩,
      fun f => ?_⟩
  · classical
    refine ⟨(finite_set_of_finite_places_above (L := L) w).toFinset, fun W => Set.Finite.mem_toFinset _, ?_⟩
    rw [sum_finite_place_exponents, h_loc_3154]
  · change (finrank ℚ K : ℝ) * ∑ W : InfinitePlace L,
        (W.mult : ℝ) * f (W.comap (algebraMap K L)) = _
    rw [sum_mult_comap, ← mul_assoc, ← Nat.cast_mul, h_loc_3154]

end w_arith.RelativeForm_1

end
