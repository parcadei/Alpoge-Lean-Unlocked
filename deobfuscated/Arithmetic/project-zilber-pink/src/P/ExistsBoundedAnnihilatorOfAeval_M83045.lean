import P.DerivationOfLeibniz_M66288

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.SelfAdjointLieProjection
open Matrix Polynomial IsLocalRing
variable {R B A A' : Type} [CommRing R] [CommRing B] [CommRing A] [CommRing A'] {p r : ℕ} {V : ValuationSubring ℂ}

def exi_101 : (Fin r → A) →ₗ[A] A[X] := Fintype.linearCombination A fun l => X ^ l.1
theorem residue_entry_eq_scaled_transpose (a : Fin r → A) : exi_101 a = ∑ l, C (a l) * X ^ l.1 := by simp [exi_101, Fintype.linearCombination_apply, smul_eq_C_mul]
theorem bounded_annihilator_coeff (a : Fin r → A) (l : Fin r) : (exi_101 a).coeff l = a l := by simp [residue_entry_eq_scaled_transpose, coeff_X_pow, Fin.val_inj]
theorem map_annihilator_matrix (f : A →+* A') (a : Fin r → A) : (exi_101 a).map f = exi_101 (f ∘ a) := by simp [residue_entry_eq_scaled_transpose, Polynomial.map_sum]
abbrev dot_product_singleton_words (f : A →+* A') : A[X][X] →+* A'[X][X] := mapRingHom (mapRingHom f)
theorem eval_frobenius_scaling (f : A →+* A') (D : A[X][X]) (a : Fin r → A) : (dot_product_singleton_words f D).eval (exi_101 (f ∘ a)) = (D.eval (exi_101 a)).map f :=
  map_annihilator_matrix f a ▸ (eval_map _ _).trans (eval₂_at_apply (mapRingHom f) _)
theorem map_derivative_eval (f : A →+* A') (D : A[X][X]) (a : Fin r → A) :
    (dot_product_singleton_words f D).derivative.eval (exi_101 (f ∘ a)) = (D.derivative.eval (exi_101 a)).map f := (congrArg _ (derivative_map _ _)).trans (eval_frobenius_scaling f _ a)
def SeparatingLevelCoordinates (r : ℕ) (Q : A[X]) (μ : ℕ) : Matrix (Fin r) (Fin r) A := of fun j l => (Q * X ^ l.1).coeff (μ + j)
theorem map_separating_matrix_det (f : A →+* A') (Q : A[X]) (μ : ℕ) : f (SeparatingLevelCoordinates r Q μ).det = (SeparatingLevelCoordinates r (Q.map f) μ).det :=
  (f.map_det _).trans (congrArg det (Matrix.ext fun j l => by simp [SeparatingLevelCoordinates, ← coeff_map]))
theorem level_determinant_ne_zero [IsDomain A] {Q : A[X]} (q : Q ≠ 0) : (SeparatingLevelCoordinates r Q Q.natDegree).det ≠ 0 := by
  rw [det_of_upperTriangular (M := SeparatingLevelCoordinates r Q Q.natDegree) fun j l (c : l < j) => coeff_eq_zero_of_natDegree_lt (by rw [natDegree_mul_X_pow _ q]; omega)]
  exact Finset.prod_ne_zero_iff.2 fun j _ => by simpa [SeparatingLevelCoordinates] using q
theorem pairing_bound_of_geometric_decay (D : A[X][X]) {I J : Ideal A} (l : J ≤ I) {u₀ u z : Fin r → A} (a : ∀ i, (u - u₀) i ∈ I) (b : ∀ i, z i ∈ J) (μ : ℕ)
    (j : Fin r) : (D.eval (exi_101 (u + z))).coeff (μ + j) - (D.eval (exi_101 u)).coeff (μ + j) -
      (SeparatingLevelCoordinates r (D.derivative.eval (exi_101 u₀)) μ *ᵥ z) j ∈ J * I := by
  have m : ∀ (I : Ideal A) (a : Fin r → A), (∀ i, a i ∈ I) → exi_101 a ∈ I.map C := fun I a t =>
    residue_entry_eq_scaled_transpose a ▸ sum_mem fun i _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (t i))
  obtain ⟨k, e⟩ := D.binomExpansion (exi_101 u) (exi_101 z)
  obtain ⟨k', e'⟩ := D.derivative.evalSubFactor (exi_101 u) (exi_101 u₀)
  rw [show (SeparatingLevelCoordinates r (D.derivative.eval (exi_101 u₀)) μ *ᵥ z) j = (D.derivative.eval (exi_101 u₀) * exi_101 z).coeff (μ + j) by
    simp [SeparatingLevelCoordinates, mulVec, dotProduct, residue_entry_eq_scaled_transpose z, Finset.mul_sum, mul_left_comm _ (C _), mul_comm (z _)], ← coeff_sub, ← coeff_sub,
    map_add exi_101, show D.eval (exi_101 u + exi_101 z) - D.eval (exi_101 u) - D.derivative.eval (exi_101 u₀) * exi_101 z =
      exi_101 z * (k' * exi_101 (u - u₀) + k * exi_101 z) by rw [map_sub]; linear_combination e + exi_101 z * e']
  exact Ideal.mem_map_C_iff.1 (Ideal.map_mul C J I ▸ Ideal.mul_mem_mul (m _ _ b) (add_mem (Ideal.mul_mem_left _ _ (m _ _ a))
    (Ideal.mul_mem_left _ _ (m _ _ fun i => l (b i))))) _
variable (i : Fin r)
def IsHypersurfacePresentation (φ : R →+* A) (u : A[X]) : MvPolynomial (Option (Fin r)) R →+* A[X][X] := MvPolynomial.eval₂Hom (C.comp (C.comp φ))
  fun q => q.elim X fun l => C ((if l = i then u else 0) - X ^ l.1)
theorem map_hypersurface_presentation_1 (f : A →+* A') (φ : R →+* A) (u : A[X]) (Δ) : dot_product_singleton_words f (IsHypersurfacePresentation i φ u Δ) = IsHypersurfacePresentation i (f.comp φ) (u.map f) Δ :=
  DFunLike.congr_fun (MvPolynomial.ringHom_ext (f := (dot_product_singleton_words f).comp (IsHypersurfacePresentation i φ u)) (by simp [IsHypersurfacePresentation]) fun q => by
    cases q <;> simp [IsHypersurfacePresentation, apply_ite (Polynomial.map f), -map_sub]) Δ
theorem hypersurface_product_expansion {K : Type} [Fintype K] {x : R →+* A} {Δ c} {a : K → Option (Fin r) → A} (u : A[X])
    (h : MvPolynomial.map x Δ = ∏ k, .C c * ∑ q, .C (a k q) * .X q) :
    IsHypersurfacePresentation i x u Δ = ∏ k, C (C c) * (C (C (a k none)) * X + C (C (a k i) * u - exi_101 fun l => a k (some l))) := by
  rw [show IsHypersurfacePresentation i x u Δ = IsHypersurfacePresentation i (.id A) u (Δ.map x) from
    (MvPolynomial.eval₂_map x _ (C.comp (C.comp (.id A))) Δ).symm, h]
  simp [IsHypersurfacePresentation, residue_entry_eq_scaled_transpose, mul_sub, apply_ite C]
variable (ι : R →+* B) (g : Fin r → B) (F₀ : Fin r → R)
def lie_germ_condition (x' : B →+* V) : Prop := x' (g i) ≠ 0 ∧ ∀ j, ∃ F, x' (g j) = x' (g i) * F ∧ ¬ IsUnit (F - x' (ι (F₀ j)))
variable {i ι g F₀}
theorem field_range_le_of_ratios_generate {K : Type} [Fintype K] {z : K → B →+* V} {x : R →+* V} {c : V} (c0 : c ≠ 0) (map_zeta_ratio_inv_action : Function.Injective z)
    (determinant_product_equations_of_fintype : ∀ x' : B →+* V, x'.comp ι = x ↔ ∃ k, z k = x') {Δ : B → MvPolynomial (Option (Fin r)) R} (unit_equation_ratio_height_le : ∀ β,
      MvPolynomial.map x (Δ β) = ∏ k, .C c * ∑ q : Option (Fin r), .C (z k (q.elim (g i * β) g)) * .X q)
    (n : ∀ x' : B →+* V, ∃ j, x' (g j) ≠ 0) (u : ∃! x' : B →+* V, x'.comp ι = x ∧ lie_germ_condition i ι g F₀ x') :
    ∃ (x' : B →+* V) (F : Fin r → V) (P : V[X][X]) (γ : V), x'.comp ι = x ∧ lie_germ_condition i ι g F₀ x' ∧ (∀ j, x' (g j) = x' (g i) * F j) ∧
      residue V ∘ F = residue V ∘ x ∘ F₀ ∧ γ ≠ 0 ∧ (P.eval (exi_101 F)).map (residue V) ≠ 0 ∧
      IsHypersurfacePresentation i x 0 (Δ 1) = C (C γ) * ((X - C (exi_101 F)) * P) ∧ ∀ β, (IsHypersurfacePresentation i x (exi_101 F) (Δ β)).coeff 1 = C (γ * x' β) * P.eval (exi_101 F) := by
  classical
  obtain ⟨x', ⟨a1, a2⟩, a3⟩ := u
  obtain ⟨k₀, rfl⟩ := (determinant_product_equations_of_fintype _).1 a1
  choose F f1 f2 using a2.2
  have map_ring_bifiltration_exp_mul_exp : ∀ j, residue V (F j) = residue V (x (F₀ j)) := fun j => a1 ▸ Ideal.Quotient.eq.2 (f2 j)
  have : ∀ k, ∃ (γ : V) (a : Fin r → V), γ ≠ 0 ∧ (∀ l, z k (g l) = γ * a l) ∧
      (k ≠ k₀ → (C (a i) * exi_101 F - exi_101 a).map (residue V) ≠ 0) := fun k => by
    have : Nonempty (Fin r) := ⟨i⟩
    obtain ⟨j, hj⟩ := Finite.exists_max fun l => V.valuation (z k (g l))
    choose a ha using fun l => (V.valuation_le_iff _ _).1 (hj l)
    replace ha : ∀ l, z k (g l) = z k (g j) * a l := fun l => Subtype.ext ((ha l).symm.trans (mul_comm _ _))
    have eventually_eq_of_equal_invariants : z k (g j) ≠ 0 := fun e => (n (z k)).elim fun l t => t (by rw [ha, e, zero_mul])
    refine ⟨_, a, eventually_eq_of_equal_invariants, ha, fun t e => t (map_zeta_ratio_inv_action (a3 _ ⟨(determinant_product_equations_of_fintype _).2 ⟨k, rfl⟩, ?_⟩))⟩
    replace e : ∀ l, residue V (a i) * residue V (F l) = residue V (a l) := fun l => by
      simpa [bounded_annihilator_coeff, sub_eq_zero] using congrArg (coeff · l) e
    obtain ⟨w, hw⟩ := (residue_ne_zero_iff_isUnit (a i)).1 (left_ne_zero_of_mul_eq_one ((e j).trans (by
      rw [← mul_left_cancel₀ eventually_eq_of_equal_invariants ((mul_one _).trans (ha j)), map_one])))
    refine ⟨ha i ▸ mul_ne_zero eventually_eq_of_equal_invariants (hw ▸ w.ne_zero), fun l => ⟨w⁻¹.1 * a l, by
      rw [ha i, ← hw, mul_assoc, w.mul_inv_cancel_left, ← ha], (residue_eq_zero_iff _).1 ?_⟩⟩
    rw [map_sub, map_mul, ← e, ← hw, ← mul_assoc, ← map_mul, w.inv_mul, map_one, one_mul, map_ring_bifiltration_exp_mul_exp, ← (determinant_product_equations_of_fintype _).2 ⟨k, rfl⟩]
    exact sub_self _
  choose γ a evr_100 blm_100 def_100 using this
  have p1 : ∀ k, (exi_101 fun l => z k (g l)) = C (γ k) * exi_101 (a k) := fun k => by
    rw [← smul_eq_C_mul, ← map_smul]; exact congrArg exi_101 (funext (blm_100 k))
  have p2 : (exi_101 fun l => z k₀ (g l)) = C (z k₀ (g i)) * exi_101 F := by rw [← smul_eq_C_mul, ← map_smul]; exact congrArg exi_101 (funext f1)
  refine ⟨_, F, ∏ k ∈ Finset.univ.erase k₀, (C (C (a k i)) * X - C (exi_101 (a k))), c * z k₀ (g i) * ∏ k ∈ Finset.univ.erase k₀, c * γ k,
    a1, a2, f1, funext map_ring_bifiltration_exp_mul_exp, mul_ne_zero (mul_ne_zero c0 a2.1) (Finset.prod_ne_zero_iff.2 fun k _ => mul_ne_zero c0 (evr_100 k)), ?_, ?_,
    fun β => ?_⟩
  · rw [eval_prod, Polynomial.map_prod]
    exact Finset.prod_ne_zero_iff.2 fun k t => by simpa only [eval_sub, eval_mul, eval_C, eval_X] using def_100 k (Finset.ne_of_mem_erase t)
  · rw [hypersurface_product_expansion i 0 (unit_equation_ratio_height_le 1), ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀), map_mul, map_mul, map_prod, map_prod,
      mul_mul_mul_comm, ← Finset.prod_mul_distrib]
    simp only [Option.elim, mul_one, mul_zero, zero_sub]
    exact congrArg₂ _ (by rw [p2]; simp only [map_mul, map_neg]; ring) (Finset.prod_congr rfl fun k _ => by
      rw [p1, blm_100]; simp only [map_mul, map_neg]; ring)
  · rw [hypersurface_product_expansion i _ (unit_equation_ratio_height_le β), ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀)]
    simp only [Option.elim]
    rw [p2, sub_self, map_zero, add_zero, mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_X_mul, coeff_zero_eq_eval_zero,
      eval_prod, eval_prod, mul_right_comm _ _ (z k₀ β), map_mul C, map_prod, mul_assoc (C _), ← Finset.prod_mul_distrib,
      ← mul_assoc, ← map_mul, map_mul (z k₀), ← mul_assoc]
    exact congrArg _ (Finset.prod_congr rfl fun k _ => by
      simp only [eval_mul, eval_add, eval_sub, eval_C, eval_X, p1, blm_100 k i, map_mul]; ring)
theorem paired_splitting_comparison [IsLocalRing A] (D : A[X][X]) {u F F' : Fin r → A} {μ : ℕ} (d : IsUnit (SeparatingLevelCoordinates r (D.derivative.eval (exi_101 u)) μ).det)
    (a : residue A ∘ F = residue A ∘ u) (a' : residue A ∘ F' = residue A ∘ u) (b : D.eval (exi_101 F) = 0)
    (b' : ∀ j : Fin r, (D.eval (exi_101 F')).coeff (μ + j) = 0) : F' = F := by
  have l : Ideal.span (Set.range (F' - F)) ≤ maximalIdeal A :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun j => Ideal.Quotient.eq.1 (congrFun (a'.trans a.symm) j))
  have e := pairing_bound_of_geometric_decay D l (fun j => Ideal.Quotient.eq.1 (congrFun a j)) (fun j => Ideal.subset_span ⟨j, rfl⟩) μ
  simp only [add_sub_cancel, b, b', coeff_zero, sub_self, zero_sub, neg_mem_iff, mul_comm _ (maximalIdeal A)] at e
  refine sub_eq_zero.1 (funext fun j => (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ (Submodule.fg_span
    (Set.finite_range (F' - F))) (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => ?_)) (maximalIdeal_le_jacobson _)).le
      (Ideal.subset_span ⟨j, rfl⟩))
  rw [show (F' - F) j = ((SeparatingLevelCoordinates r (D.derivative.eval (exi_101 u)) μ)⁻¹ *ᵥ SeparatingLevelCoordinates r (D.derivative.eval (exi_101 u)) μ *ᵥ (F' - F)) j by
    rw [mulVec_mulVec, nonsing_inv_mul _ d, one_mulVec], mulVec, dotProduct]
  exact sum_mem fun k _ => Ideal.mul_mem_left _ _ (e k)
theorem coefficient_property_of_finite_expansion {Y : (A →+* V) → Prop} (coordinate_condition_comp : ¬ IsUnit (p : V)) (p0 : (p : V) ≠ 0) (d : ∀ f, ¬ (p : A) ∣ f → ∃ y, Y y ∧ IsUnit (y f))
    (a : ℕ) (f : A) (h : ∀ y, Y y → (p : V) ^ a ∣ y f) : (p : A) ^ a ∣ f := by
  induction a generalizing f with
  | zero => simp
  | succ a ih =>
    obtain ⟨f, rfl⟩ : (p : A) ∣ f := by_contra fun c => (d f c).elim fun y t =>
      coordinate_condition_comp (isUnit_of_dvd_unit ((dvd_pow_self _ a.succ_ne_zero).trans (h y t.1)) t.2)
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih f fun y t => (mul_dvd_mul_iff_left p0).1 (by simpa only [pow_succ', map_mul, map_natCast] using h y t))
theorem analytic_coordinate_estimate {𝒳 : Set (R →+* V)} (hp : p.Prime) (weierstrass_invariants_and_torsion_mem : IsRegular (p : R)) [IsHausdorff (Ideal.span {(p : R)}) R] (P : Prime (p : R))
    (coordinate_condition_comp : ¬ IsUnit (p : V)) (group_action_of_lie_data : ι.Finite) (exists_unique_adic_variable_lift : (Localization.awayMap ι p).Etale) (n : ∀ x' : B →+* V, ∃ j, x' (g j) ≠ 0)
    (d : ∀ f, ¬ (p : R) ∣ f → ∃ x ∈ 𝒳, IsUnit (x f)) (u : ∀ x ∈ 𝒳, ∃! x' : B →+* V, x'.comp ι = x ∧ lie_germ_condition i ι g F₀ x') :
    ∃ h, ¬ (p : R) ∣ h ∧ ∀ (S : Type) [CommRing S] (η : R →+* S), IsRegular (p : S) ∧ IsAdicComplete (Ideal.span {(p : S)}) S →
    IsUnit (η h) → (∀ f, ¬ (p : S) ∣ f → ∃ y : S →+* V, y.comp η ∈ 𝒳 ∧ IsUnit (y f)) →
    ∃ (s : B →+* S) (F : Fin r → S), s.comp ι = η ∧ (∀ j, s (g j) = s (g i) * F j ∧ (p : S) ∣ F j - η (F₀ j)) ∧
      (∀ y : S →+* V, y.comp η ∈ 𝒳 → lie_germ_condition i ι g F₀ (y.comp s)) ∧ ∃ v ∈ η.range ⊔ Subring.closure (Set.range F), IsRegular v ∧
        ∀ β, v * s β ∈ η.range ⊔ Subring.closure (Set.range F) := by
  have := homogeneous_family_estimate P weierstrass_invariants_and_torsion_mem
  have p0 : (p : V) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have nd : ∀ {a b : R}, ¬ (p : R) ∣ a → ¬ (p : R) ∣ b → ¬ (p : R) ∣ a * b := fun a b c => (P.dvd_or_dvd c).elim a b
  obtain ⟨h₀, h0, h_loc_24364, hΔ⟩ := exists_finite_etale_lifts (κ := Option (Fin r)) (V := V) ι hp.ne_zero group_action_of_lie_data exists_unique_adic_variable_lift
  obtain ⟨k, h₁, rfl, h1⟩ := (prime_power_separation (π := (p : R))).2 h₀ h0
  obtain ⟨Δ, h_loc_13579⟩ : ∃ Δ : B → _, ∀ β, Δ β = h_loc_24364 fun q => q.elim (g i * β) g := ⟨_, fun _ => rfl⟩
  have PT := fun (x : R →+* V) m (t : IsUnit (x h₁)) => have c : x (p ^ k * h₁) ≠ 0 := by simp [p0, t.ne_zero]
    (hΔ x c).elim fun _ a => a.elim fun _ a => a.elim fun z a => field_range_le_of_ratios_generate c a.1 a.2.1 (Δ := Δ) (fun β => h_loc_13579 β ▸ a.2.2 _) n (u x m)
  have packing_count : ∀ x : R →+* V, dot_product_singleton_words x (IsHypersurfacePresentation i (.id R) 0 (Δ 1)) = IsHypersurfacePresentation i x 0 (Δ 1) := fun x => by rw [map_hypersurface_presentation_1, Polynomial.map_zero]; rfl
  obtain ⟨a, D, e, d0⟩ : ∃ a D, IsHypersurfacePresentation i (.id R) 0 (Δ 1) = C (C (p : R)) ^ a * D ∧ ¬ C (C (p : R)) ∣ D :=
    ⟨_, (FiniteMultiplicity.not_iff_forall.not_right.2 fun c => by
      obtain ⟨x, m, t⟩ := d h₁ h1
      obtain ⟨-, F, W, γ, -, -, -, -, symmetric_shear_conjugation, wei_121, e, -⟩ := PT x m t
      simp only [← map_pow, C_dvd_iff_dvd_coeff] at c
      rw [← packing_count, show IsHypersurfacePresentation i (.id R) 0 (Δ 1) = 0 from ext fun a => ext fun b => prime_power_separation.1 _ fun k => c k a b, map_zero] at e
      exact mul_ne_zero (by simpa) (mul_ne_zero (X_sub_C_ne_zero _) fun o => wei_121 (by simp [o])) e.symm).exists_eq_pow_mul_and_not_dvd⟩
  simp only [C_dvd_iff_dvd_coeff, not_forall] at d0
  obtain ⟨a1, a2, d0⟩ := d0
  have PT : ∀ x ∈ 𝒳, IsUnit (x h₁) → ∃ (x' : B →+* V) (F : Fin r → V), x'.comp ι = x ∧ lie_germ_condition i ι g F₀ x' ∧
      (∀ j, x' (g j) = x' (g i) * F j) ∧ residue V ∘ F = residue V ∘ x ∘ F₀ ∧ (dot_product_singleton_words x D).eval (exi_101 F) = 0 ∧
      (IsUnit (x ((D.coeff a1).coeff a2)) → ((dot_product_singleton_words x D).derivative.eval (exi_101 F)).map (residue V) ≠ 0) ∧
      ∀ β, (IsHypersurfacePresentation i x (exi_101 F) (Δ β)).coeff 1 = C (p ^ a * x' β) * (dot_product_singleton_words x D).derivative.eval (exi_101 F) := fun x m t => by
    obtain ⟨x', F, W, γ, evr_100, blm_100, def_100, par_102, symmetric_shear_conjugation, wei_121, o, auxiliary_height_bound⟩ := PT x m t
    rw [← packing_count, e, map_mul, show dot_product_singleton_words x (C (C (p : R)) ^ a) = C (C ((p : V) ^ a)) by simp] at o
    have def_101 := congrArg (fun E => E.derivative.eval (exi_101 F)) o
    simp only [derivative_mul, derivative_C, derivative_sub, derivative_X, zero_mul, zero_add, sub_zero, one_mul, eval_mul,
      eval_add, eval_C, eval_sub, eval_X, sub_self, add_zero] at def_101
    refine ⟨x', F, evr_100, blm_100, def_100, par_102, (mul_eq_zero_iff_left (C_ne_zero.2 (pow_ne_zero a p0))).1 (by
      simpa only [eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, mul_zero] using congrArg (eval (exi_101 F)) o),
      fun c z => wei_121 ?_, fun β => by rw [auxiliary_height_bound, map_mul, map_mul, mul_right_comm, ← def_101, mul_right_comm]⟩
    obtain ⟨w, hw⟩ : γ ∣ p ^ a := c.dvd_mul_right.1 ⟨_, by
      simpa only [coeff_C_mul, coe_mapRingHom, coeff_map] using congrArg (fun E => (E.coeff a1).coeff a2) o⟩
    rw [hw, map_mul, mul_assoc] at def_101
    rw [← mul_left_cancel₀ (C_ne_zero.2 symmetric_shear_conjugation) def_101, Polynomial.map_mul, z, mul_zero]
  have := (Ideal.span_singleton_prime P.1).2 P
  have q0 : (D.derivative.eval (exi_101 F₀)).map (Ideal.Quotient.mk (.span {(p : R)})) ≠ 0 := fun c => by
    obtain ⟨x, m, t⟩ := d _ (nd h1 d0)
    rw [map_mul, IsUnit.mul_iff] at t
    obtain ⟨-, F, -, -, -, b, -, o, -⟩ := PT x m t.1
    refine o t.2 (ext fun j => ?_)
    obtain ⟨w, hw⟩ := (Ideal.Quotient.eq_zero_iff_dvd _ _).1 ((coeff_map _ j).symm.trans (congrArg (coeff · j) c))
    rw [← map_derivative_eval, b, map_derivative_eval, map_derivative_eval, coeff_map, coeff_map, hw, map_mul, map_mul, map_natCast x, (residue_eq_zero_iff _).2 coordinate_condition_comp,
      zero_mul, coeff_zero]
  have inverse_matrix_relations : ∀ j, (p : R) ∣ (D.eval (exi_101 F₀)).coeff j := fun j => by_contra fun c => by
    obtain ⟨x, m, t⟩ := d _ (nd h1 c)
    rw [map_mul, IsUnit.mul_iff] at t
    obtain ⟨-, F, -, -, -, b, o, -⟩ := PT x m t.1
    refine (residue_ne_zero_iff_isUnit _).2 t.2 ?_
    rw [← coeff_map, ← coeff_map, ← eval_frobenius_scaling, ← eval_frobenius_scaling, ← b, eval_frobenius_scaling, o]; simp
  have bracket_quadratic_form_le := level_determinant_ne_zero (r := r) q0
  rw [← leadingCoeff_ne_zero, leadingCoeff, coeff_map] at q0
  rw [← map_separating_matrix_det] at bracket_quadratic_form_le
  generalize natDegree (R := R ⧸ Ideal.span {(p : R)}) _ = μ at q0 bracket_quadratic_form_le
  refine ⟨_, nd h1 (nd (mt (Ideal.Quotient.eq_zero_iff_dvd _ _).2 bracket_quadratic_form_le) (mt (Ideal.Quotient.eq_zero_iff_dvd _ _).2 q0)),
    fun S _ η ⟨derivation_residue_set, _⟩ t derivative_transformed_section => ?_⟩
  rw [map_mul, map_mul, IsUnit.mul_iff, IsUnit.mul_iff, map_separating_matrix_det, ← coeff_map, ← map_derivative_eval] at t
  obtain ⟨w, ⟨tez_100, twm_100⟩, -⟩ := exists_unique_adic_solution (I := .span {(p : S)}) (fun w j => ((dot_product_singleton_words η D).eval (exi_101 (η ∘ F₀ + w))).coeff (μ + j.1)) t.2.1
    (fun j => by rw [add_zero, eval_frobenius_scaling, coeff_map]; exact span_prime_le_comap η (Ideal.mem_span_singleton.2 (inverse_matrix_relations _))) fun k v z b c j => by
      simpa only [add_assoc, ← pow_succ] using! pairing_bound_of_geometric_decay (dot_product_singleton_words η D) (Ideal.pow_le_self k.succ_ne_zero) (u := η ∘ F₀ + v)
        (fun j => by simpa using b j) c μ j
  replace tez_100 : ∀ j, (η ∘ F₀ + w) j - η (F₀ j) ∈ Ideal.span {(p : S)} := by simpa using tez_100
  generalize η ∘ F₀ + w = F at tez_100 twm_100
  obtain ⟨v, wed_100⟩ : IsUnit (((dot_product_singleton_words η D).derivative.eval (exi_101 F)).coeff μ) := by
    simpa using is_unit_of_adic_congruence t.2.2 (Ideal.Quotient.eq.1 (show Ideal.Quotient.mk (.span {(p : S)})
      (((dot_product_singleton_words η D).derivative.eval (exi_101 F)).coeff μ) = Ideal.Quotient.mk _ (((dot_product_singleton_words η D).derivative.eval (exi_101 (η ∘ F₀))).coeff μ) by
        rw [← coeff_map, ← coeff_map, ← map_derivative_eval, ← map_derivative_eval]; congr 3
        exact congrArg exi_101 (_root_.funext fun j => Ideal.Quotient.eq.2 (tez_100 j))))
  have : ∀ y : S →+* V, y.comp η ∈ 𝒳 → ∃ x' : B →+* V, x'.comp ι = y.comp η ∧ lie_germ_condition i ι g F₀ x' ∧ (∀ j, x' (g j) = x' (g i) * y (F j)) ∧
      ∀ β, y (((IsHypersurfacePresentation i η (exi_101 F) (Δ β)).coeff 1).coeff μ) = p ^ a * (x' β * y v) := fun y m => by
    obtain ⟨x', F', evr_100, blm_100, def_100, par_102, auxiliary_height_bound, -, polynomial_matrix_data_1⟩ := PT _ m (t.1.map y)
    have c : dot_product_singleton_words (y.comp η) D = dot_product_singleton_words y (dot_product_singleton_words η D) := by simp [Polynomial.map_map, mapRingHom_comp]
    rw [c] at auxiliary_height_bound polynomial_matrix_data_1
    obtain rfl : y ∘ F = F' := paired_splitting_comparison _ (u := y ∘ η ∘ F₀) (μ := μ) (by rw [map_derivative_eval, ← map_separating_matrix_det]; exact t.2.1.map y) par_102
      (funext fun j => Ideal.Quotient.eq.2 ((Ideal.span_singleton_le_iff_mem _).2 coordinate_condition_comp (map_sub y _ _ ▸ span_prime_le_comap y (tez_100 j)))) auxiliary_height_bound
      fun j => by rw [eval_frobenius_scaling, coeff_map, congrFun twm_100 j]; exact map_zero y
    refine ⟨x', evr_100, blm_100, def_100, fun β => ?_⟩
    have := polynomial_matrix_data_1 β
    rw [map_derivative_eval, ← map_annihilator_matrix, ← map_hypersurface_presentation_1, coe_mapRingHom (mapRingHom y), coeff_map, coe_mapRingHom y] at this
    rw [← coeff_map, this, coeff_C_mul, coeff_map, wed_100, mul_assoc]
  choose x' c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation using this
  choose c hc using fun β => coefficient_property_of_finite_expansion coordinate_condition_comp p0 derivative_transformed_section a _ fun y m => ⟨_, integer_ring_criterion_of_saturation y m β⟩
  have distinguished_filtration : ∀ y m β, y (v⁻¹.1 * c β) = x' y m β := fun y m β => by
    have := integer_ring_criterion_of_saturation y m β
    rw [hc, map_mul, map_pow, map_natCast] at this
    rw [map_mul, mul_left_cancel₀ (pow_ne_zero a p0) this, mul_left_comm, ← map_mul, v.inv_mul, map_one, mul_one]
  have ex : ∀ {f f' : S}, (∀ y : S →+* V, y.comp η ∈ 𝒳 → y f = y f') → f = f' := fun o => sub_eq_zero.1 (prime_power_separation.1 _ fun k =>
    coefficient_property_of_finite_expansion coordinate_condition_comp p0 derivative_transformed_section k _ fun y m => by rw [map_sub, o y m, sub_self]; exact dvd_zero _)
  obtain ⟨s, hs⟩ : ∃ s : B →+* S, ∀ β, s β = v⁻¹.1 * c β := ⟨
    { toFun β := v⁻¹.1 * c β
      map_one' := ex fun y m => by rw [distinguished_filtration y m, map_one, map_one]
      map_mul' _ _ := ex fun y m => by rw [distinguished_filtration y m, map_mul (x' y m), map_mul y, distinguished_filtration y m, distinguished_filtration y m]
      map_zero' := ex fun y m => by rw [distinguished_filtration y m, map_zero, map_zero]
      map_add' _ _ := ex fun y m => by rw [distinguished_filtration y m, map_add (x' y m), map_add y, distinguished_filtration y m, distinguished_filtration y m] }, fun _ => rfl⟩
  simp only [← hs] at distinguished_filtration
  have T : ∀ β, (p : S) ^ a * v.1 * s β ∈ η.range ⊔ Subring.closure (Set.range F) := fun β => by
    rw [hs, mul_assoc, v.mul_inv_cancel_left, ← hc]
    have := map_hypersurface_presentation_1 i (Subring.subtype _) (η.codRestrict (η.range ⊔ Subring.closure (Set.range F)) fun z =>
      le_sup_left (a := η.range) ⟨z, rfl⟩) (exi_101 fun j => ⟨F j, le_sup_right (a := η.range) (Subring.subset_closure ⟨j, rfl⟩)⟩) (Δ β)
    rw [map_annihilator_matrix] at this
    rw [show IsHypersurfacePresentation i η (exi_101 F) (Δ β) = _ from this.symm, coe_mapRingHom, coeff_map, coe_mapRingHom, coeff_map]
    exact Subtype.prop _
  exact ⟨s, F, RingHom.ext fun z => ex fun y m => (distinguished_filtration y m _).trans (DFunLike.congr_fun (c1 y m) z), fun j => ⟨ex fun y m => by
    rw [map_mul, distinguished_filtration y m, distinguished_filtration y m, curve_point_vanishing_of_fiber_hypotheses], Ideal.mem_span_singleton.1 (tez_100 j)⟩, fun y m => (RingHom.ext (distinguished_filtration y m) : y.comp s = _) ▸ c2 y m,
    _, by simpa using T 1, (derivation_residue_set.pow a).mul v.isRegular, T⟩

end finite_scale_index.SelfAdjointLieProjection
