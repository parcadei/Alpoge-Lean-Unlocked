import P.CompareCompatibleMatrixImages_M35072
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra
open Matrix finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {R : Type} [CommRing R]
open binary_lie_comparison_property (Mat_100 complex_vector_locus SeparatedWeightBounds BoundedProductRing)
variable {g g' s s' : transform_compatible n R} {w w' : complex_vector_locus l}

theorem map_matrix_ad_difference {R' : Type} [CommRing R'] (φ : R →+* R') (g : transform_compatible n R) (i) : φ.mapMatrix (g * ad H.L R (Pi.single i 1) - ad H.L R (g *ᵥ Pi.single i 1) * g) =
    φ.mapMatrix g * ad H.L R' (Pi.single i 1) - ad H.L R' (φ.mapMatrix g *ᵥ Pi.single i 1) * φ.mapMatrix g := by
  rw [map_sub, map_mul, map_mul, coeff_derivative_recurrence, coeff_derivative_recurrence]
  congr 2 <;> ext <;> simp [ad, Matrix.sum_apply]
theorem map_parabolic_lie_automorphism {R' : Type} [CommRing R'] (φ : R →+* R') (h : SurjectiveParabolicLieEndomorphism H.L g) : SurjectiveParabolicLieEndomorphism H.L (φ.mapMatrix g) :=
  bounded_ratio_multiplier_of_joint_hypotheses fun i => sub_eq_zero.1 (by rw [← map_matrix_ad_difference, h, sub_self, map_zero])
theorem rational_adjoint_span_map {R' : Type} [CommRing R'] (φ : R →+* R') (h : Mat_100 H w g) : Mat_100 H w (φ.mapMatrix g) := fun a b f => by simp [h a b f]
variable (H) in
structure Com_101 (w : complex_vector_locus l) (g g' : transform_compatible n R) : Prop where
  inv : g * g' = 1
  hm : SurjectiveParabolicLieEndomorphism H.L g
  mon : Mat_100 H w g
  isi_100 : ∀ a b k, H.wt b = Pi.single k 1 → H.wt a = w (H.wt b) → g a b = 1
theorem Com_101.map {R' : Type} [CommRing R'] (φ : R →+* R') (h : Com_101 H w g g') : Com_101 H w (φ.mapMatrix g) (φ.mapMatrix g') :=
  ⟨by rw [← map_mul, h.inv, map_one], map_parabolic_lie_automorphism φ h.hm, rational_adjoint_span_map φ h.mon, fun a b k p q => by simp [h.isi_100 a b k p q]⟩
theorem Com_101.exi_108 {ι : Type} {A : ι → Type} [∀ i, CommRing (A i)] (φ : ∀ i, R →+* A i) (inj : ∀ a, (∀ i, φ i a = 0) → a = 0)
    (h : ∀ i, Com_101 H w ((φ i).mapMatrix g) ((φ i).mapMatrix g')) : Com_101 H w g g' :=
  have k : ∀ {M N : transform_compatible n R}, (∀ i, (φ i).mapMatrix (M - N) = 0) → M = N := fun e =>
    sub_eq_zero.1 (Matrix.ext fun a b => inj _ fun i => congrFun₂ (e i) a b)
  ⟨k fun i => by rw [map_sub, map_mul, (h i).inv, map_one, sub_self], bounded_ratio_multiplier_of_joint_hypotheses fun j => k fun i => by rw [map_matrix_ad_difference, (h i).hm, sub_self],
    fun a b f => inj _ fun i => (h i).mon a b f, fun a b k p q => sub_eq_zero.1 (inj _ fun i => by
      rw [map_sub, map_one, sub_eq_zero]; exact (h i).isi_100 a b k p q)⟩
theorem Com_101.lift_unique_of_jacobian (δ : SeparatedWeightBounds H R) (hw : ∀ b, ∃ a, H.wt a = w (H.wt b)) (h : Com_101 H w g g') (h' : Com_101 H w s s') : g = s ∧ g' = s' := by
  obtain ⟨u, -, e⟩ := binary_lie_comparison_property.mem_coordinate_space_iff.1 (δ.tor (A := ⊤) ((h.hm.exi_104 h.inv).mul h'.hm) (binary_lie_comparison_property.mul_reverse_mul_eq_one (mul_eq_one_comm.1 h.inv) h'.inv)
    (h'.mon.valuation_of_directional_difference (h.mon.exi_104 h.inv)) fun _ => trivial)
  replace e : s = g * binary_lie_comparison_property.exists_uniform_fixed_space_bounds H u := by rw [← e, ← mul_assoc, h.inv, one_mul]
  obtain rfl : u = 1 := funext fun k => Units.ext (by
    obtain ⟨b, hb⟩ := δ.exists_uniformization_lattice.base.1 k
    obtain ⟨a, ha⟩ := hw b
    have := h'.isi_100 a b k hb ha
    rwa [e, binary_lie_comparison_property.exists_uniform_fixed_space_bounds, mul_diagonal, h.isi_100 a b k hb ha, one_mul, hb, binary_lie_comparison_property.unit_product_single] at this)
  rw [binary_lie_comparison_property.germ_map_one, mul_one] at e
  exact ⟨e.symm, right_inv_eq_right_inv h.inv (e ▸ h'.inv)⟩
variable (H) in
def complex_weight_condition_1 (w : complex_vector_locus l) : Prop := (∀ b, ∃ a, H.wt a = w (H.wt b)) ∧ (∀ b, ∃ a, H.wt a = w.symm (H.wt b)) ∧ ∀ v, w v ⬝ᵥ 1 = v ⬝ᵥ 1
theorem Std.finite_weights_of_standard (σ : Std H) : {w | complex_weight_condition_1 H w}.Finite :=
  Set.Finite.of_injOn (f := fun (w : complex_vector_locus l) b => w (H.wt b)) (t := {f | ∀ b, f b ∈ Set.range H.wt}) (fun _ h => h.1)
    (fun _ _ _ _ e => σ.ext_on_weights (congrFun e)) (Set.Finite.pi' fun _ => Set.finite_range _)
theorem Std.bracket_eq_zero_of_fixed_by_pow (σ : Std H) (h1 : ∀ b, ∃ a, H.wt a = w (H.wt b)) (h2 : ∀ b, ∃ a, H.wt a = w.symm (H.wt b))
    (h : ∀ v, AlgebraicCoordinateData H 1 ⊤ v → 0 ≤ w v ⬝ᵥ 1) : complex_weight_condition_1 H w := by
  have r := binary_lie_comparison_property.bounded_product_of_standard (Λ := ⊤) σ
  have p : ∀ k, AlgebraicCoordinateData H 1 ⊤ (Pi.single k 1) := fun k => ⟨σ.base.1 k, trivial, by simp⟩
  have q : ∀ {w : complex_vector_locus l}, (∀ v, AlgebraicCoordinateData H 1 ⊤ v → AlgebraicCoordinateData H 1 ⊤ (w v)) → ∀ v, AlgebraicCoordinateData H 1 ⊤ v → v ⬝ᵥ 1 ≤ w v ⬝ᵥ 1 := fun {w} h v a => by
    obtain ⟨b, rfl⟩ := a.1
    have z := (σ.base.2 b).resolve_right fun c => a.2.2.not_ge (Finset.sum_nonpos fun k _ => by simpa using c k)
    conv_rhs => rw [pi_eq_sum_univ' (H.wt b), map_sum, sum_dotProduct]
    exact Finset.sum_le_sum fun k _ => by
      rw [map_zsmul, smul_dotProduct]; exact mul_le_mul_of_nonneg_left (h _ (p k)).2.2 (z k)
  have a1 : ∀ v, AlgebraicCoordinateData H 1 ⊤ v → AlgebraicCoordinateData H 1 ⊤ (w v) := fun v a => by
    obtain ⟨b, rfl⟩ := a.1
    exact (σ.exi_200 r (h1 b) trivial ((map_ne_zero_iff w w.injective).2 a.eval_ne_zero_iff_eventually)).resolve_right fun c => (h _ a).not_gt (by simpa using c.2.2)
  have a2 : ∀ v, AlgebraicCoordinateData H 1 ⊤ v → AlgebraicCoordinateData H 1 ⊤ (w.symm v) := fun v a => by
    obtain ⟨b, rfl⟩ := a.1
    exact (σ.exi_200 r (h2 b) trivial ((map_ne_zero_iff _ w.symm.injective).2 a.eval_ne_zero_iff_eventually)).resolve_right fun c => a.prime_power_window_not (by simpa using a1 _ c)
  refine ⟨h1, h2, fun v => ?_⟩
  rw [pi_eq_sum_univ' v, map_sum, sum_dotProduct, sum_dotProduct]
  exact Finset.sum_congr rfl fun k _ => by
    rw [map_zsmul, smul_dotProduct, smul_dotProduct, le_antisymm (q a1 _ (p k)) (by simpa using q a2 _ (a1 _ (p k)))]
theorem exists_transformed_weight [Nontrivial R] (h : Mat_100 H w g) (e : g * g' = 1) (b) : ∃ a, H.wt a = w (H.wt b) :=
  (binary_lie_comparison_property.exists_ne_zero_in_column e b).imp fun a f => not_not.1 (mt (h a b) f)
theorem SeparatedWeightHypotheses.exists_generic_factorization {k : Type} [Field k] {g g' : transform_compatible n k} (γ : SeparatedWeightHypotheses H k) (δ : SeparatedWeightBounds H k) (μ : ConvexEquivariantParametrization H k) (hm : SurjectiveParabolicLieEndomorphism H.L g) (e : g * g' = 1) :
    ∃ w, complex_weight_condition_1 H w ∧ ∃ s s', Com_101 H w s s' ∧ s' * g ∈ G H ⊤ ⊤ := by
  obtain ⟨u, u1, v, v1, w, h⟩ := γ.exists_weight_subgroup_factorization (Λ := ⊤) μ (binary_lie_comparison_property.bounded_product_of_standard γ.exists_uniformization_lattice) hm e (fun _ _ _ a => (a trivial).elim)
    (off_diagonal_corner_vanishing.2 fun _ _ _ a => (a trivial).elim)
  obtain ⟨ω, def_101, ist_100⟩ := γ.exists_uniformization_lattice.mem_comap_height_bound ⊤ 1 fun k => w (Pi.single k 1) ⬝ᵥ 1
  obtain ⟨s, s1, w', s2, rfl⟩ := γ.exists_adjoint_lift def_101
  obtain ⟨u', mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, -⟩ := γ.exists_right_inverse_mem (mem_group_of_mem_valued_subfield u1)
  obtain ⟨r, -, r2, -⟩ := γ.exists_right_inverse_mem (mul_mem (mem_group_of_mem_valued_subfield v1) s1)
  have h1 := h.mul s2
  have e1 := binary_lie_comparison_property.mul_reverse_mul_eq_one (binary_lie_comparison_property.mul_reverse_mul_eq_one triple_sub_one_mul_eq_zero e) r2
  rw [← mul_assoc (u * g)] at e1
  choose b hb using γ.exists_uniformization_lattice.base.1
  choose a ha using fun j => binary_lie_comparison_property.exists_ne_zero_in_column e1 (b j)
  obtain ⟨z, hz⟩ : ∃ z : Fin l → kˣ, ∀ j, (u * g * v * s) (a j) (b j) * z j = 1 :=
    ⟨fun j => (Units.mk0 _ (ha j))⁻¹, fun j => mul_inv_cancel₀ (ha j)⟩
  have t1 := mul_mem (mul_mem (mem_group_of_mem_valued_subfield v1) s1) (mem_group_of_mem_torus (binary_lie_comparison_property.unit_parameter_mem_torus z))
  obtain ⟨t, t2, matrix_submodule_bound_combined, -⟩ := γ.exists_right_inverse_mem t1
  have h2 : Mat_100 H (w'.trans w) _ := h1.mul (binary_lie_comparison_property.rational_adjoint_span_of_mem (binary_lie_comparison_property.unit_parameter_mem_torus z))
  have e2 := binary_lie_comparison_property.mul_reverse_mul_eq_one (binary_lie_comparison_property.mul_reverse_mul_eq_one triple_sub_one_mul_eq_zero e) matrix_submodule_bound_combined
  have dot_product_singleton_words := ((γ.generated_le_weight_submonoid (mem_group_of_mem_valued_subfield u1)).1.mul hm).mul (γ.generated_le_weight_submonoid t1).1
  rw [← mul_assoc (u * g), ← mul_assoc (u * g)] at e2 dot_product_singleton_words
  have deformed_anticommutator := exists_transformed_weight (h2.exi_104 e2) (mul_eq_one_comm.1 e2)
  refine ⟨_, γ.exists_uniformization_lattice.bracket_eq_zero_of_fixed_by_pow (exists_transformed_weight h1 e1) deformed_anticommutator fun y p => (ist_100 y p).trans_eq ?_, _, _, ⟨e2, dot_product_singleton_words, h2, fun i j c p q => ?_⟩, ?_⟩
  · show w' y ⬝ᵥ _ = w (w' y) ⬝ᵥ 1
    conv_rhs => rw [pi_eq_sum_univ' (w' y), map_sum, sum_dotProduct]
    exact Finset.sum_congr rfl fun k _ => by rw [map_zsmul, smul_dotProduct, smul_eq_mul]
  · have eventually_eq_of_equal_invariants : H.wt j ≠ 0 := by simp [p]
    obtain rfl := H.one j (b c)      (p.trans (hb c).symm) eventually_eq_of_equal_invariants
    obtain rfl : a c = i := by_contra fun f => ha c (h1.homogeneous_gradient_estimate eventually_eq_of_equal_invariants q _ f)
    rw [binary_lie_comparison_property.exists_uniform_fixed_space_bounds, mul_diagonal, p, binary_lie_comparison_property.unit_product_single, hz]
  · have := mul_mem (mul_mem_group_of_weight_map δ (dot_product_singleton_words.exi_104 e2) (mul_eq_one_comm.1 e2) (h2.exi_104 e2) deformed_anticommutator (fun _ _ => AddSubgroup.mem_top _) mem_subfield_of_algebraic_sequence) t2
    rwa [mul_assoc (u * g), mul_assoc (u * g), mul_assoc, mul_assoc (u * g), matrix_submodule_bound_combined, mul_one, mul_assoc, ← mul_assoc u', mul_eq_one_comm.1 triple_sub_one_mul_eq_zero,
      one_mul] at this

open TensorProduct in
theorem Std.algebra_map_of_algebraic_image (σ : Std H) (hw : ∀ b, ∃ a, H.wt a = w (H.wt b)) {K : Type} [Field K] [CharZero K] {t t' : transform_compatible n K} (s : Com_101 H w t t') :
    ∃ g g' : transform_compatible n ℚ, Com_101 H w g g' := by
  obtain ⟨c, hc⟩ := binary_lie_comparison_property.auxiliary_family_mono σ
  obtain ⟨e1, e2⟩ := Com_101.lift_unique_of_jacobian ((hc c le_rfl ℚ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit).map (algebraMap ℚ (K ⊗[ℚ] K))) hw
    (s.map Algebra.TensorProduct.includeLeftRingHom) (s.map (Algebra.TensorProduct.includeRight (R := ℚ)).toRingHom)
  obtain ⟨f, hf⟩ := (Algebra.linearMap ℚ K).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ K).injective)
  have q : ∀ a : K, a ⊗ₜ[ℚ] (1 : K) = 1 ⊗ₜ a → algebraMap ℚ K (f a) = a := fun a e => by
    simpa [show f 1 = 1 by simpa using LinearMap.congr_fun hf 1, Algebra.smul_def] using
      congrArg (fun z => TensorProduct.lid ℚ K (f.rTensor K z)) e
  refine ⟨t.map f, t'.map f, Com_101.exi_108 (fun _ : Unit => algebraMap ℚ K) (fun a e => (map_eq_zero _).1 (e ())) fun _ => ?_⟩
  rwa [show (algebraMap ℚ K).mapMatrix (t.map f) = t from Matrix.ext fun a b => q _ (congrFun₂ e1 a b),
    show (algebraMap ℚ K).mapMatrix (t'.map f) = t' from Matrix.ext fun a b => q _ (congrFun₂ e2 a b)]
theorem Std.eval_zero_or_eventually_ne_zero (σ : Std H) (hw : ∀ b, ∃ a, H.wt a = w (H.wt b))
    (h : ∀ c : ℕ, ∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧ ∃ g g' : transform_compatible n k, Com_101 H w g g') : ∃ g g' : transform_compatible n ℚ, Com_101 H w g g' := by
  choose k inst u g g' h using h
  obtain ⟨p, hp, -, d⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal (∀ c, k c)) ((nonZeroDivisors ℤ).map (Int.castRingHom _))
    (Set.disjoint_left.2 (by
      rintro _ a ⟨z, b, rfl⟩
      exact (abs_val_eq_one_of_valuation_eq_one (u z.natAbs) (nonZeroDivisors.ne_zero b) le_rfl).ne_zero (congrFun (Ideal.mem_bot.1 a) _)))
  let K := FractionRing ((∀ c, k c) ⧸ p)
  let φ := (algebraMap _ K).comp (Ideal.Quotient.mk p)
  have : CharZero K := charZero_of_inj_zero fun z e => by_contra fun f => Set.disjoint_left.1 d (Ideal.Quotient.eq_zero_iff_mem.1
    (IsFractionRing.to_map_eq_zero_iff.1 ((map_natCast φ z).trans e))) ⟨z, mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast f), map_natCast _ z⟩
  exact σ.algebra_map_of_algebraic_image hw ((Com_101.exi_108 (g := of fun a b c => g c a b) (g' := of fun a b c => g' c a b) (Pi.evalRingHom k) (fun _ => funext) h).map φ)
def scaled_from_cols_weight_le (r : R) (δ : transform_compatible n ℤ) : transform_compatible n R := r • δ.map (Int.cast : ℤ → R)
theorem map_scaled_block {R' : Type} [CommRing R'] (φ : R →+* R') (r : R) (δ : transform_compatible n ℤ) : φ.mapMatrix (scaled_from_cols_weight_le r δ) = scaled_from_cols_weight_le (φ r) δ := by
  ext; simp [scaled_from_cols_weight_le]
theorem Com_101.eventually_transfer_to_alg_closed_fields {N : ℤ} {δ δ' : transform_compatible n ℤ} (is_compatible_lie_extension : N ≠ 0) (h : Com_101 H w (scaled_from_cols_weight_le (N : ℚ)⁻¹ δ) (scaled_from_cols_weight_le (N : ℚ)⁻¹ δ')) {r : R} (e : N * r = 1) :
    Com_101 H w (scaled_from_cols_weight_le r δ) (scaled_from_cols_weight_le r δ') := by
  have k : ∀ {R : Type} [CommRing R] {r : R}, N * r = 1 → ∃ φ : Localization.Away N →+* R, φ (IsLocalization.Away.invSelf N) = r :=
    fun {R} _ r e => ⟨IsLocalization.Away.lift N (g := Int.castRingHom R) (IsUnit.of_mul_eq_one r e), (IsUnit.of_mul_eq_one r e).mul_left_cancel (by
      rw [e, ← map_intCast (IsLocalization.Away.lift (S := Localization.Away N) N (g := Int.castRingHom R) (IsUnit.of_mul_eq_one r e)), ← map_mul,
        ← eq_intCast (algebraMap ℤ (Localization.Away N)), IsLocalization.Away.mul_invSelf, map_one])⟩
  obtain ⟨φ, rfl⟩ := k e
  obtain ⟨ψ, f⟩ := k (mul_inv_cancel₀ (Int.cast_ne_zero.2 is_compatible_lie_extension : (N : ℚ) ≠ 0))
  rw [← map_scaled_block, ← map_scaled_block]
  refine (Com_101.exi_108 (fun _ : Unit => ψ) (fun a z => ?_) fun _ => by rwa [map_scaled_block, map_scaled_block, f]).map φ
  obtain ⟨⟨b, t⟩, q⟩ := IsLocalization.surj (Submonoid.powers N) a
  have := congrArg ψ q
  rw [map_mul, z (), zero_mul, eq_intCast, map_intCast, eq_comm, Int.cast_eq_zero] at this
  exact (IsLocalization.map_units _ t).mul_left_eq_zero.1 (q.trans (by rw [this, map_zero]))
theorem Std.block_perturbation_estimate (σ : Std H) (hw : ∀ b, ∃ a, H.wt a = w (H.wt b)) : ∃ c₀, ∀ c : ℕ, c₀ ≤ c → ∃ δ δ' : transform_compatible n ℤ,
    (∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧ ∃ g g' : transform_compatible n k, Com_101 H w g g') →
      ∀ (R : Type) [CommRing R] (r : R), c.factorial * r = 1 → Com_101 H w (scaled_from_cols_weight_le r δ) (scaled_from_cols_weight_le r δ') := by
  by_cases h : ∃ g g' : transform_compatible n ℚ, Com_101 H w g g'
  · obtain ⟨g, g', h⟩ := h
    obtain ⟨c₀, hc⟩ := Finite.exists_le fun p : Fin n × Fin n => (g p.1 p.2).den + (g' p.1 p.2).den
    refine ⟨c₀, fun c e => ?_⟩
    have k : ∀ g : transform_compatible n ℚ, (∀ a b, (g a b).den ≤ c) → ∃ δ, scaled_from_cols_weight_le ((c.factorial : ℤ) : ℚ)⁻¹ δ = g := fun g p => by
      choose z hz using fun a b => Nat.dvd_factorial (g a b).den_pos (p a b)
      refine ⟨of fun a b => (g a b).num * z a b, Matrix.ext fun a b => ?_⟩
      show _ * (((g a b).num * z a b : ℤ) : ℚ) = _
      rw [inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast c.factorial_ne_zero), hz a b]
      push_cast
      rw [mul_right_comm, Rat.den_mul_eq_num]
    obtain ⟨δ, rfl⟩ := k g fun a b => (le_of_add_le_left (hc (a, b))).trans e
    obtain ⟨δ', rfl⟩ := k g' fun a b => (le_of_add_le_right (hc (a, b))).trans e
    exact ⟨δ, δ', fun _ R _ r f => h.eventually_transfer_to_alg_closed_fields (by exact_mod_cast c.factorial_ne_zero) (by exact_mod_cast f)⟩
  · obtain ⟨c₀, hc⟩ := not_forall.1 (mt (σ.eval_zero_or_eventually_ne_zero hw) h)
    exact ⟨c₀, fun c e => ⟨0, 0, fun ⟨k, i, u, s⟩ =>
      (hc ⟨k, i, isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial e)) u, s⟩).elim⟩⟩

theorem zilber_pink_height_bound_holds_2 : zilber_pink_height_bound_13 := fun n l H σ => by
  obtain ⟨c1, c0, h1⟩ := σ.exists_factorial_unit_threshold_of_std
  obtain ⟨c2, h2⟩ := exists_parametrization_ker_eq_prime (H := H)
  have := σ.finite_weights_of_standard.to_subtype
  choose curve_point_vanishing_of_fiber_hypotheses D D' hD using fun w : {w | complex_weight_condition_1 H w} => σ.block_perturbation_estimate w.2.1
  obtain ⟨integer_ring_criterion_of_saturation, h4⟩ := Finite.exists_le curve_point_vanishing_of_fiber_hypotheses
  obtain ⟨c, e1, e2, spe_100⟩ : ∃ c, c1 ≤ c ∧ c2 ≤ c ∧ ∀ w, curve_point_vanishing_of_fiber_hypotheses w ≤ c := ⟨c1 + c2 + integer_ring_criterion_of_saturation, by omega, by omega, fun w => (h4 w).trans le_add_self⟩
  refine ⟨c, c0.trans_le e1, fun _ => ⟨((Set.toFinite {w : {w | complex_weight_condition_1 H w} | ∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧
    ∃ g g' : transform_compatible n k, Com_101 H w.1 g g'}).image fun w => D w c (spe_100 w)).toFinset, ?_, fun R _ _ ok g => ?_⟩⟩
  · simp only [Set.Finite.mem_toFinset]
    rintro _ ⟨w, a, rfl⟩ i j f
    have z : (c.factorial : ℚ) ≠ 0 := by exact_mod_cast c.factorial_ne_zero
    rw [← w.2.2.2 (H.wt j), not_not.1 (mt ((hD w c (spe_100 w) a ℚ _ (mul_inv_cancel₀ z)).mon i j) (by simpa [scaled_from_cols_weight_le, z] using f))]
  simp only [Set.Finite.mem_toFinset]
  obtain ⟨γ, δ⟩ := h1 c e1 R ok.unit'
  obtain ⟨r, hr⟩ := ok.unit'.exists_right_inv
  have q : ∀ (d : transform_compatible n ℤ) k, (c.factorial : R) • g = d.map (Int.cast : ℤ → R) * k ↔ g = scaled_from_cols_weight_le r d * k := fun d k => by
    rw [scaled_from_cols_weight_le, smul_mul_assoc]
    exact ⟨fun e => by rw [← e, smul_smul, mul_comm, hr, one_smul], fun e => by rw [e, smul_smul, hr, one_smul]⟩
  simp only [q, canonical_order_change_frame γ.two]
  refine ⟨fun h => ?_, ?_⟩
  swap
  · rintro ⟨_, ⟨⟨w, a, rfl⟩, k, b, rfl⟩, -⟩
    have s := hD w c (spe_100 w) a R r hr
    exact ⟨(IsUnit.of_mul_eq_one _ s.inv).mul (γ.product_automorphism_of_fixed_vectors b).1, s.hm.mul (γ.product_automorphism_of_fixed_vectors b).2⟩
  let φ := IsLocalRing.residue R
  have u : IsUnit (c.factorial : IsLocalRing.ResidueField R) := map_natCast φ _ ▸ ok.unit'.map φ
  obtain ⟨g', e⟩ := h.1.exists_right_inv
  obtain ⟨w, tez_100, s, s', s1, s2⟩ := (γ.map φ).exists_generic_factorization (δ.map φ) (h2 c e2 _ u) (map_parabolic_lie_automorphism φ h.2) (by rw [← map_mul, e, map_one])
  have t := hD ⟨w, tez_100⟩ c (spe_100 _) ⟨_, _, u, _, _, s1⟩ R r hr
  have shifted_commutator_sandwich_eq_zero := γ.lift (Λ := ⊤) δ φ IsLocalRing.residue_surjective ((t.hm.exi_104 t.inv).mul h.2) (binary_lie_comparison_property.mul_reverse_mul_eq_one (mul_eq_one_comm.1 t.inv) e)
    (fun _ _ a => (a trivial).elim) (fun _ _ a => (a trivial).elim) (by rwa [map_mul, ← (Com_101.lift_unique_of_jacobian (δ.map φ) tez_100.1 s1 (t.map φ)).2])
  refine ⟨_, ⟨⟨⟨w, tez_100⟩, ⟨_, _, u, _, _, s1⟩, rfl⟩, _, shifted_commutator_sandwich_eq_zero, by rw [← mul_assoc, t.inv, one_mul]⟩, ?_⟩
  rintro _ ⟨⟨⟨v, v1⟩, a, rfl⟩, k, b, rfl⟩
  obtain ⟨k', evr_100, blm_100, -⟩ := γ.exists_right_inverse_mem b
  have mul_106 := mul_mem shifted_commutator_sandwich_eq_zero evr_100
  rw [mul_assoc, mul_assoc, blm_100, mul_one] at mul_106
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := (γ.map φ).weight_action_mem_weyl_group (δ.map φ) (map_matrix_mem_top φ γ.two mul_106) (rational_adjoint_span_map φ ((t.mon.exi_104 t.inv).mul (hD _ c (spe_100 _) a R r hr).mon))
  obtain rfl : v = w := AddEquiv.ext fun y => w.symm_apply_eq.1 (LinearMap.congr_fun (σ.positive_system_stabilizer_trivial (binary_lie_comparison_property.bounded_product_of_standard σ) ad_mul_vec_eq_inclusion_mul_ad_mul_projection fun z p =>
    ⟨(σ.weight_range_and_lattice_congruence ad_mul_vec_eq_inclusion_mul_ad_mul_projection).1 z p.1, trivial, p.2.2.trans_eq ((v1.2.2 z).symm.trans ((congrArg (· ⬝ᵥ 1) (w.apply_symm_apply _)).symm.trans (tez_100.2.2 _)))⟩) y)
  rfl

end finite_scale_index.growth_subalgebra
