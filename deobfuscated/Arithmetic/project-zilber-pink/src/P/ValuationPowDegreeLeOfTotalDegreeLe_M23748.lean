import P.IntegralFieldRealization_M61042
import P.IsolateWeightComponent_M45588
import P.AnalyticAtOfLocalCondition_M59094

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding.LocalSubgroupData
open Matrix finite_scale_index.L Polynomial Submodule
open SiegelGeometry (upper_half_plane_relation power_series_order_ideal PlaceSpecialization)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem exists_integral_projection_columns {n : ℕ} (U : RootCorootAxioms n) : ∃ a : Fin n → complex_coordinate_condition n ℤ, (∀ j, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a j) ∈ U) ∧ ∀ x ∈ U, ∑ j, x j • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a j) = x := by
  obtain ⟨p, hp⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  obtain ⟨c, hc⟩ : ∃ c : complex_coordinate_condition n ℤ →ₗ[ℤ] complex_coordinate_condition n ℚ, ∀ x, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x = c x := ⟨(Algebra.linearMap ℤ ℚ).compLeft _, fun _ => rfl⟩
  obtain ⟨f, k⟩ : ∃ f : complex_coordinate_condition n ℤ →ₗ[ℤ] complex_coordinate_condition n ℚ, ∀ x, f x = 0 ↔ c x ∈ U :=
    ⟨(LinearMap.id - U.subtype ∘ₗ p).restrictScalars ℤ ∘ₗ c, fun x => sub_eq_zero.trans
      ⟨fun e => (congrArg (· ∈ U) e).mpr (p _).2, fun m => (congrArg Subtype.val (LinearMap.congr_fun hp ⟨_, m⟩)).symm⟩⟩
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨π, p1, p2⟩ : ∃ π : complex_coordinate_condition n ℤ →ₗ[ℤ] complex_coordinate_condition n ℤ, (∀ x, f (π x) = 0) ∧ ∀ x, f x = 0 → π x = x :=
    ⟨LinearMap.id - s ∘ₗ f.rangeRestrict, fun x => (map_sub f _ _).trans
      (sub_eq_zero.2 (congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict x))).symm),
      fun x e => sub_eq_self.2 ((congrArg s (Subtype.ext e)).trans s.map_zero)⟩
  refine ⟨fun j => π fun k => if j = k then 1 else 0, fun j => hc _ ▸ (k _).1 (p1 _), fun x m => ?_⟩
  obtain ⟨⟨d, d0⟩, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose z hz using hd
  have e : c z = d • x := (hc z).symm.trans (funext hz)
  refine smul_right_injective _ (nonZeroDivisors.ne_zero d0) ?_
  have := (c ∘ₗ π).pi_apply_eq_sum_univ z
  rw [LinearMap.comp_apply, p2 z ((k z).2 (e ▸ zsmul_mem m d)), e] at this
  simp only [this, Finset.smul_sum, ← smul_assoc, hc]
  exact Finset.sum_congr rfl fun j _ => (congrArg (· • _) (hz j).symm).trans (Int.cast_smul_eq_zsmul ℚ _ _)
theorem exists_finite_span_of_integral_generators {A : Type} [Ring A] {x : κ → A} (exists_integral_commutator_expansion : ∀ i j, x i * x j - x j * x i ∈ span ℤ (Set.range x))
    (h : ∀ i, IsIntegral ℤ (x i)) : ∃ (F : Type) (_ : Fintype F) (w : F → A),
      ∀ a ∈ Algebra.adjoin ℤ (Set.range x), a ∈ span ℤ (Set.range w) := by
  choose p p1 p2 using h
  refine ⟨_, inferInstance, _, fun a => adjoin_mem_span_bounded_words exists_integral_commutator_expansion (e := ∑ i, (p i).natDegree) fun i => ?_⟩
  rw [← aeval_X_pow (R := ℤ), ← aeval_modByMonic_eq_self_of_root (q := p i) (hx := p2 i), aeval_eq_sum_range]
  refine sum_mem fun j m => smul_mem _ _ ?_
  have := linear_coeff_mem_growth_subalgebra (x := x) (R := ℤ) (List.replicate j i) (List.length_replicate.trans_le ((Finset.mem_range_succ_iff.1 m).trans
    ((natDegree_modByMonic_le _ (p1 i)).trans
      (Finset.single_le_sum (f := fun i => (p i).natDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))))
  rwa [List.map_replicate, List.prod_replicate] at this
theorem valuation_pow_degree_le_of_total_degree_le {x : κ → Matrix ι ι ℚ} (exists_integral_commutator_expansion : ∀ i j, x i * x j - x j * x i ∈ span ℤ (Set.range x)) (h : ∀ i, IsIntegral ℤ (x i)) :
    ∃ N : ℕ, 0 < N ∧ ∀ (K : Type) [Field K] [CharZero K] (Γ : Subring K),
      ∀ o ∈ Algebra.adjoin Γ (Set.range fun i => map_mod_principal K (x i)), (N : K) • o ∈ Γ.matrix := by
  obtain ⟨F, _, w, k⟩ := exists_finite_span_of_integral_generators exists_integral_commutator_expansion h
  obtain ⟨N, is_compatible_lie_extension, z⟩ := exists_nat_smul_matrix (Matrix.of fun (f : F × ι) j => w f.1 f.2 j)
  have z' : ∀ a ∈ span ℤ (Set.range w), satisfies_polynomial_system_1 ((N : ℚ) • a) := fun a m => by
    induction m using span_induction with
    | mem _ m => obtain ⟨f, rfl⟩ := m; exact fun i j => z (f, i) j
    | zero => rw [smul_zero]; exact zero_satisfies_polynomial_system
    | add _ _ _ _ p q => rw [smul_add]; exact p.add q
    | smul c _ _ p => rw [smul_comm]; exact fun i j => zsmul_mem (p i j) c
  refine ⟨N, is_compatible_lie_extension, fun K _ _ Γ o m => ?_⟩
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at m
  induction m using span_induction with
  | mem _ m =>
    obtain ⟨o, c, rfl⟩ := (Submonoid.closure_le (S := (Algebra.adjoin ℤ (Set.range x)).toSubmonoid.map
      (Rat.castHom K).mapMatrix)).2 (Set.range_subset_iff.2 fun i => ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩, rfl⟩) m
    exact fun i j => by simpa using (z' o (k o c)).pow_mul_mem_of_span_mul_le Γ i j
  | zero => rw [smul_zero]; exact zero_mem _
  | add _ _ _ _ p q => rw [smul_add]; exact add_mem p q
  | smul c _ _ p => rw [smul_comm]; exact fun i j => Γ.mul_mem c.2 (p i j)
theorem integral_of_injective_map [DecidableEq κ] {l : ℕ} [Fact l.Prime] (Ψ : Matrix ι ι ℚ_[l] →ₐ[ℚ_[l]] Matrix κ κ ℚ_[l]) (i : Function.Injective Ψ)
    {x : Matrix ι ι ℚ_[l]} (h : Int_100 (Ψ x)) : Int_100 x := by
  obtain ⟨f, hf⟩ := Ψ.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 i)
  choose t ht using fun p : κ × κ => exists_padic_matrix_bound (f (single p.1 p.2 1))
  obtain ⟨s, h⟩ := h
  refine ⟨∑ p, t p + s, fun k => ?_⟩
  have k' : ∀ w ∈ padic_matrix_subring l, bounded_complexity_polynomial_locus (∑ p, t p : ℕ) (f w) := fun w m => by
    rw [matrix_eq_sum_single w, bounded_complexity_polynomial_locus]; simp only [map_sum, Finset.smul_sum]
    refine sum_mem fun a _ => sum_mem fun b _ => ?_
    rw [show single a b (w a b) = w a b • single a b 1 by simp, map_smul, smul_comm]
    exact fun i j => (PadicInt.subring l).mul_mem (m a b) (candidate_span_mono (ht (a, b))
      (Nat.cast_le.2 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))) i j)
  have := k' _ (h k)
  rwa [map_smul, ← map_pow, show f (Ψ (x ^ k)) = x ^ k from LinearMap.congr_fun hf _, level_locus_prime_pow_smul_iff, ← Nat.cast_add] at this

variable {D : IsHypersurfacePresentation} {U : RootCorootAxioms D.n} {ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ} {i : Matrix ι ι ℚ} {K : Type} [Field K] [CharZero K]
variable (U ρ i) in
def BoundedAnalyticChart (m : ℕ) (Γ : Subring K) : Set (Matrix ι ι K) := insert (map_mod_principal K i)
  ((fun x => (m : K) • matrix_lattice_of_coprime_level ρ K x) '' {x ∈ span K ((fun (x : complex_coordinate_condition D.n ℚ) j => (x j : K)) '' U) | ∀ j, x j ∈ Γ})
theorem chart_map_eq_image [DecidableEq κ] (f : Matrix ι ι ℚ →ₐ[ℚ] Matrix κ κ ℚ) (f' : Matrix ι ι K →ₐ[K] Matrix κ κ K)
    (h : ∀ x, map_mod_principal K (f x) = f' (map_mod_principal K x)) (m : ℕ) (Γ : Subring K) : BoundedAnalyticChart U (f.toLinearMap ∘ₗ ρ) (f i) m Γ = f' '' BoundedAnalyticChart U ρ i m Γ := by
  simp only [BoundedAnalyticChart, Set.image_insert_eq, Set.image_image, map_mod_principal_compatibility ρ f f' h, map_smul, h]
theorem ad_int_cast_real (a : complex_coordinate_condition D.n ℤ) : ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) = (ad D.L ℤ a).map (Int.castRingHom ℚ) := Matrix.ext fun i j => by
  simp only [ad, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul]; rfl
section
variable (s : D.Sub U) (d : D.aev_100 U = U) (b : ∀ x ∈ U, ∀ z ∈ U, ρ (ad D.L ℚ x *ᵥ z) = ρ x * ρ z - ρ z * ρ x)
include s d b
theorem is_algebraic_of_forall_valuation_subrings {a : complex_coordinate_condition D.n ℤ} (m : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ U) : IsIntegral ℤ (((Fintype.card ι).factorial : ℚ) • ρ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) := by
  obtain ⟨φ, h_inj_147⟩ : ∃ φ : Matrix ι ι ℚ →ₐ[ℚ] Matrix ι ι ℂ, Function.Injective φ :=
    ⟨(Algebra.ofId ℚ ℂ).mapMatrix, Matrix.map_injective Rat.cast_injective⟩
  have k : ∀ q : ℤ[X], ∀ x ∈ U, aeval (LinearMap.mulLeft ℂ (φ (ρ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a))) - LinearMap.mulRight ℂ (φ (ρ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)))) q (φ (ρ x)) =
      φ (ρ (aeval (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) q *ᵥ x)) := fun q => by
    induction q using Polynomial.induction_on with
    | C c => intro x _; simp only [aeval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, map_zsmul]; rfl
    | add p q u v => intro x h; simp only [map_add, add_mulVec, LinearMap.add_apply, u x h, v x h]
    | monomial n c u =>
      intro x h
      rw [pow_succ, ← mul_assoc, map_mul _ _ X, map_mul _ _ X, aeval_X, aeval_X, ← mulVec_mulVec, ← u _ (s _ m x h), b _ m x h,
        map_sub, map_mul φ, map_mul φ]; rfl
  refine (isIntegral_algHom_iff (φ.restrictScalars ℤ) h_inj_147).1 ?_
  convert factorial_smul_is_integral (X := φ (ρ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a))) (𝒴 := (fun x => φ (ρ x)) '' U) ((span_le (p := ((span ℂ _).restrictScalars ℚ).comap
    (φ.toLinearMap ∘ₗ ρ))).2 (by
      rintro _ ⟨x, u, z, v, rfl⟩
      exact subset_span ⟨_, ⟨x, u, rfl⟩, _, ⟨z, v, rfl⟩, by simp [b x u z v]⟩) (d.ge m)) (ad D.L ℤ a).charpoly_monic (by
      rintro _ ⟨x, h, rfl⟩
      rw [k _ x h, show ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) = (Int.castRingHom ℚ).mapMatrix.toIntAlgHom (ad D.L ℤ a) from ad_int_cast_real a,
        aeval_algHom_apply, aeval_self_charpoly]
      simp) using 1
  simp only [Nat.cast_smul_eq_nsmul, map_nsmul]; rfl
theorem exists_uniform_lattice_bound_1 (ite_101 : i * i = -1) (c : ∀ x ∈ U, i * ρ x = ρ x * i) : ∃ N : ℕ, 0 < N ∧ ∀ (K : Type) [Field K] [CharZero K]
    (Γ : Subring K), ∀ o ∈ Submonoid.closure (BoundedAnalyticChart U ρ i (Fintype.card ι).factorial Γ), (N : K) • o ∈ Γ.matrix := by
  obtain ⟨a, a1, a2⟩ := exists_integral_projection_columns U
  have it := fun j => is_algebraic_of_forall_valuation_subrings s d b (a1 j)
  generalize (Fintype.card ι).factorial = m at it
  obtain ⟨w, wei_121, tez_100⟩ : ∃ w : Option (Fin D.n) → Matrix ι ι ℚ, w none = i ∧ ∀ j, w (some j) = (m : ℚ) • ρ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a j)) :=
    ⟨fun j => j.elim i fun j => (m : ℚ) • ρ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a j)), rfl, fun _ => rfl⟩
  obtain ⟨N, is_compatible_lie_extension, o⟩ := valuation_pow_degree_le_of_total_degree_le (x := w) (by
    rintro (_ | j) (_ | k)
    iterate 3 simp [wei_121, tez_100, c _ (a1 _)]
    simp only [tez_100, smul_mul_smul_comm, ← smul_sub, ← b _ (a1 j) _ (a1 k)]
    rw [← a2 _ (s _ (a1 j) _ (a1 k)), map_sum, Finset.smul_sum]
    refine sum_mem fun r _ => ?_
    convert smul_mem _ (m * (ad D.L ℤ (a j) *ᵥ a k) r) (subset_span (R := ℤ) (Set.mem_range_self (f := w) (some r))) using 1
    rw [tez_100, ← Int.cast_smul_eq_zsmul ℚ, map_smul, smul_smul, smul_smul, mul_right_comm, ad_int_cast_real, Int.cast_mul, Int.cast_natCast]
    exact congrArg (fun t => ((m : ℚ) * t * m) • _) ((Int.castRingHom ℚ).map_mulVec _ _ r).symm)
    (Option.forall.2 ⟨.of_pow two_pos (by rw [pow_two, wei_121, ite_101]; exact isIntegral_one.neg), fun j => tez_100 j ▸ it j⟩)
  refine ⟨N, is_compatible_lie_extension, fun K _ _ Γ x h => o K Γ x ?_⟩
  have q : ∀ j, map_mod_principal K (w j) ∈ Algebra.adjoin Γ (Set.range fun j => map_mod_principal K (w j)) := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  generalize Algebra.adjoin Γ (Set.range fun j => map_mod_principal K (w j)) = A at q
  refine (Submonoid.closure_le (S := A.toSubmonoid)).2 (Set.insert_subset (wei_121 ▸ q none) ?_) h
  rintro _ ⟨x, ⟨h, h'⟩, rfl⟩
  have : (m : K) • matrix_lattice_of_coprime_level ρ K x = ∑ j, x j • map_mod_principal K (w (some j)) := (span_le (p := LinearMap.eqLocus ((m : K) • matrix_lattice_of_coprime_level ρ K)
    (Fintype.linearCombination K fun j => map_mod_principal K (w (some j))))).2 (by
      rintro _ ⟨x, h, rfl⟩
      change (m : K) • matrix_lattice_of_coprime_level ρ K (fun j => x j) = ∑ j, (x j : K) • map_mod_principal K (w (some j))
      rw [matrix_extension_rat_cast]
      conv_lhs => rw [← a2 x h, map_sum]
      ext; simp [tez_100, Matrix.sum_apply, Finset.mul_sum, mul_left_comm]) h
  simp only [this]
  exact A.sum_mem fun j _ => A.smul_mem (q _) ⟨x j, h' j⟩
end
variable {g : ℕ}
theorem map_symplectic_form_1 (K : Type) [Field K] [CharZero K] : map_mod_principal K (J (Fin g) ℚ) = J (Fin g) K := Matrix.map_J _ (Rat.castHom K)
theorem specialization_map_scalar {x : upper_half_plane_relation g ℚ} (h : PlaceSpecialization x) : PlaceSpecialization (map_mod_principal K x) := by
  have := congrArg (Rat.castHom K).mapMatrix h
  rw [map_add, map_mul, map_mul, map_zero] at this
  rwa [PlaceSpecialization, ← map_symplectic_form_1]
theorem specialization_of_mem_chart {ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ} {i : upper_half_plane_relation g ℚ} (c : PlaceSpecialization i) (h : ∀ x ∈ U, PlaceSpecialization (ρ x)) (m : ℕ) (Γ : Subring K) :
    ∀ z ∈ BoundedAnalyticChart U ρ i m Γ, PlaceSpecialization z := by
  rintro _ (rfl | ⟨x, a, rfl⟩)
  · exact specialization_map_scalar c
  simp only [← map_smul]
  exact (span_le (p := LinearMap.ker ((LinearMap.mulRight K (J (Fin g) K) ∘ₗ (transposeLinearEquiv _ _ K K).toLinearMap +
    LinearMap.mulLeft K (J (Fin g) K)) ∘ₗ matrix_lattice_of_coprime_level ρ K))).2 (by
      rintro _ ⟨x, a, rfl⟩
      change PlaceSpecialization (matrix_lattice_of_coprime_level ρ K _)
      rw [matrix_extension_rat_cast]; exact specialization_map_scalar (h x a)) (smul_mem _ _ a.1)
theorem exists_natural_matrix_embedding {B B' : upper_half_plane_relation g ℚ} (z : satisfies_polynomial_system_1 B) (h : B * B' = 1) : ∃ E : NaturalMatrixEmbedding (J (Fin g) ℚ) (4 * Fintype.card (power_series_order_ideal g)),
    ∀ (K : Type) [Field K] [CharZero K] (Γ : Subring K) x, map_mod_principal K B' * x * map_mod_principal K B ∈ Γ.matrix →
      map_mod_principal K B' * (-J (Fin g) K * xᵀ * J (Fin g) K) * map_mod_principal K B ∈ Γ.matrix → E.Ψ K x ∈ Γ.matrix := by
  have h1 : ∀ (K : Type) [Field K] [CharZero K], map_mod_principal K B * map_mod_principal K B' = 1 := fun K _ _ => by rw [← map_mod_principal_mul, h, map_rat_matrix_one]
  have h2 : ∀ (K : Type) [Field K] [CharZero K] (x : upper_half_plane_relation g K), map_mod_principal K B * (map_mod_principal K B' * x) = x := fun K _ _ x => by
    rw [← mul_assoc, h1, one_mul]
  have h3 : ∀ x, B'ᵀ * (Bᵀ * x) = x := fun x => by rw [← mul_assoc, ← transpose_mul, h, transpose_one, one_mul]
  obtain ⟨E, e⟩ := exists_map_of_aeval_eq_zero_iff (Bᵀ * J (Fin g) ℚ * B) (B' * (J (Fin g) ℚ)ᵀ * B'ᵀ) ((z.trdeg_of_independent_coordinate_polynomials.mul (by
    rw [← Matrix.map_J _ (Int.castRingHom ℚ)]; exact integer_matrix_satisfies_system _)).mul z) (by simp [J_transpose, mul_assoc]) (by
      simp only [mul_assoc, h3]
      rw [← mul_assoc _ (J _ _), J_transpose, neg_mul, J_squared, neg_neg, one_mul, mul_eq_one_comm.1 h])
  refine ⟨⟨fun K _ _ => (E.Ψ K).comp (matrix_conj_alg_hom _ _ (h1 K) (mul_eq_one_comm.1 (h1 K))), fun K _ _ x => (E.map K _).trans
    (congrArg _ ((map_mod_principal_mul K _ B).trans (congrArg (· * _) (map_mod_principal_mul K B' x)))), fun K _ _ x y e => ?_, fun x a => E.sp _ ?_,
    fun x a => E.pos _ ?_⟩, fun K _ _ Γ x a b => e K Γ _ a fun i j => ?_⟩
  · simpa only [mul_assoc, h1, h2, mul_one] using
      congrArg (map_mod_principal K B * · * map_mod_principal K B') (show map_mod_principal K B' * x * map_mod_principal K B = map_mod_principal K B' * y * map_mod_principal K B from E.inj K e)
  · change (B' * x * B)ᵀ * _ + _ * (B' * x * B) = 0
    simpa only [mul_assoc, h3, show ∀ x, B * (B' * x) = x from h2 ℚ, transpose_mul, mul_add, add_mul, mul_zero, zero_mul] using
      congrArg (Bᵀ * · * B) a
  · change (-(_ * (map_mod_principal ℝ B' * x * map_mod_principal ℝ B))).PosDef
    convert a.conjTranspose_mul_mul_same (B := map_mod_principal ℝ B) (mulVec_injective_of_isUnit (.of_mul_eq_one _ (h1 ℝ))) using 1
    simp only [map_mod_principal_mul, mul_assoc, h2, mul_neg, neg_mul]; rfl
  change (_ * (map_mod_principal K B' * x * map_mod_principal K B) * _ : upper_half_plane_relation g K) i j ∈ Γ
  convert show (map_mod_principal K B' * (-J (Fin g) K * xᵀ * J (Fin g) K) * map_mod_principal K B)ᵀ i j ∈ Γ from b j i using 3
  simp only [map_mod_principal_mul, mul_assoc, h2, transpose_mul, transpose_transpose, transpose_neg, ← map_symplectic_form_1 K, J_transpose]
  simp only [map_mod_principal, ← transpose_map, J_transpose, Matrix.map_neg _ Rat.cast_neg, neg_mul, mul_neg, neg_neg]

end finite_scale_index.ClosedProjectiveEmbedding.LocalSubgroupData
