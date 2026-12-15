module
public import P.CompatiblePolynomialPresentation_M72428

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open w_arith.exists_symplectic_action_with_shift.Core MvPolynomial IntermediateField

namespace FactorialBounds

def finite_dimension_bound (b : ℕ) : ℕ := b.factorial * (3 * (b * (b.factorial * 2)))

def field_extension_bound (b : ℕ) : ℕ :=
  2 * (b + (finite_dimension_bound b + (finite_dimension_bound b + (b * 2 + (b * b + (1 + (finite_dimension_bound b + 1) ^ b * 3))))))

def growth_bound (G : ℕ → ℕ) (b : ℕ) : ℕ := b + G b

theorem card_tensor_density_operator_le {d b : ℕ} (h : d ≤ b) : Fintype.card (TensorDensityOperator d) ≤ finite_dimension_bound b := by
  have inj : Function.Injective fun a : TensorDensityOperator d => (a.perm, a.coord, a.start, a.eventual_galois_of_transcendence_basis, a.shift) := by
    rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
    rfl
  refine (Fintype.card_le_of_injective _ inj).trans ?_
  simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_bool, finite_dimension_bound]
  have hf := Nat.factorial_le h
  gcongr

theorem card_frame_family_le {d s b : ℕ} (hd : d ≤ b) (hs : s ≤ b) (S : Finset (Frame d s)) :
    Fintype.card (frame_family_type d s S) ≤ field_extension_bound b := by
  have hc := card_tensor_density_operator_le hd
  have hS : Fintype.card S ≤ (finite_dimension_bound b + 1) ^ b := by
    rw [Fintype.card_coe]
    refine (Finset.card_le_univ S).trans ?_
    rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
    exact (Nat.pow_le_pow_left (Nat.succ_le_succ hc) s).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hs)
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, Fintype.card_unit, field_extension_bound]
  gcongr

theorem fraction_field_image_mono (hH : arithmetic_point_stability) {X a b s : ℕ} {K : extension_index s} {f : K} (hX : 2 ≤ X) (h : IsFractionFieldImage X a f)
    (hab : a ≤ b) : IsFractionFieldImage X b f := by
  obtain ⟨y, z, hy, hz, auxiliary_polynomial_substitution_1, sz, h_loc_8439, e⟩ := h
  exact ⟨y, z, hy, hz, (hH s X a b y y hX).1 auxiliary_polynomial_substitution_1 hab, (hH s X a b z z hX).1 sz hab, h_loc_8439, e⟩

theorem map_aeval_integer_polynomial {R S ι : Type} [CommRing R] [CommRing S] [Algebra ℤ R] [Algebra ℤ S] (f : R →+* S) (v : ι → R)
    (P : MvPolynomial ι ℤ) : f (aeval v P) = aeval (fun i => f (v i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, eq_intCast (algebraMap ℤ R), eq_intCast (algebraMap ℤ S), map_intCast]
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P i hP => rw [map_mul, map_mul, map_mul, hP, aeval_X, aeval_X]

theorem specialized_root_pow_factorial_eq_one {X b s d : ℕ} {t : Fin s → ℚ} {c : Fin d → ℂ} (𝔽 : ArithmeticSpecialization_1 X b s d t c) :
    𝔽.roots_of_unity_eq_of_dist_lt_one ^ d.factorial = 1 := by
  apply Subtype.ext
  have e := congrArg (fun y : integral_coordinate_family_1 s => (y : integral_index_type s)) 𝔽.hζ.2.1
  simpa [ArithmeticSpecialization_1.roots_of_unity_eq_of_dist_lt_one] using e

theorem exists_integer_polynomial_in_conjugates {X b s d : ℕ} {t : Fin s → ℚ} {c : Fin d → ℂ} (𝔽 : ArithmeticSpecialization_1 X b s d t c)
    (j : Fin s) : ∃ P : MvPolynomial (Fin d) ℤ, aeval 𝔽.conj P = extension_index_element (integral_coordinates 𝔽.Θ) j := by
  obtain ⟨P, hP⟩ := 𝔽.coords j
  refine ⟨P, (algebraMap (integral_coordinates 𝔽.Θ) (integral_index_type s)).injective ?_⟩
  have hc : (fun i => algebraMap (integral_coordinates 𝔽.Θ) (integral_index_type s) (𝔽.conj i)) =
      fun i => (𝔽.y i : integral_index_type s) / 𝔽.g₀ := by
    funext i
    rw [ArithmeticSpecialization_1.conj, map_div₀, map_intCast]
    rfl
  rw [map_aeval_integer_polynomial, hc, hP, extension_index_element, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  rfl

end FactorialBounds
open FactorialBounds

def iteration_cutoff (G : ℕ → ℕ) (b : ℕ) : ℕ :=
  growth_bound G (growth_bound G (growth_bound G (growth_bound G (growth_bound G b))) + field_extension_bound b) + (G b + b).factorial

theorem bound_transfer_of_majorant {G G' : ℕ → ℕ} (hH : arithmetic_point_stability) (hS : intermediate_field_integrality_2) (hF : is_field_bound G)
    (hD : nonempty_coordinate_derivations) (hT : FilteredUnitFamily G) (hR : field_extension_growth_condition_2 G) (hV : presentation_transform_complexity_bounds G) (hA : theta_products_nonzero_and_fraction_field_image G) (hM : intermediate_field_bound_condition_5)
    (hP : embedding_stabilizer_condition) (hQ : number_field_extension_condition_76) (hG : ∀ b, iteration_cutoff G b ≤ G' b) : growth_majorant_condition G' := by
  intro X b s r d F _ _ x₀ S₀ hd hsr h0 h1 hX hdb hs
  have qua_113 : s ≤ b := by omega
  have σ : Fin d ≃ (F →ₐ[ℚ] ℂ) := (Fintype.equivFinOfCardEq ((AlgHom.card ℚ F ℂ).trans hd)).symm
  obtain ⟨𝔽⟩ := hF X b s r d F x₀ S₀ σ hd hsr (by omega) hX hdb
  haveI : FiniteDimensional (extension_index_2 s) (integral_coordinates 𝔽.Θ) :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  obtain ⟨𝒟⟩ := hD s (integral_coordinates 𝔽.Θ)
  have hn := hG b
  rw [iteration_cutoff] at hn
  generalize e₁ : growth_bound G b = b₁ at hn
  generalize e₂ : growth_bound G b₁ = b₂ at hn
  generalize e₃ : growth_bound G b₂ = b₃ at hn
  generalize e₄ : growth_bound G b₃ + field_extension_bound b = b₄ at hn
  rw [growth_bound] at e₁ e₂ e₃ e₄ hn
  have house : ∀ n, G b ≤ n → arithmetic_point_condition X n 𝔽.Θ := fun n h => (hH s X (G b) n 𝔽.Θ 𝔽.Θ hX).1 𝔽.hΘ.1 h
  have values := hV X (G b) b₁ s d _ _ 𝔽 hX (by omega) (by omega) (by omega)
  obtain ⟨S, root, par, pos, P, scaled_root_bound, dif_105, h_le_937, h_loc_12449⟩ := hT X b₂ s (TensorDensityOperator d) 𝔽.Θ 𝒟
    (eval_tensor_density 𝔽.roots_of_unity_eq_of_dist_lt_one 𝔽.conj) hX hs (by omega) (house _ (by omega)) (𝔽.hΘ.2.trans (by omega))
    fun a => fraction_field_image_mono hH hX (values a).1 (by omega)
  let 𝒯 : RootedPolynomialTree 𝒟 (eval_tensor_density 𝔽.roots_of_unity_eq_of_dist_lt_one 𝔽.conj) X (G b₂) S := ⟨root, par, pos, P, scaled_root_bound, dif_105, h_le_937, h_loc_12449⟩
  have family := hA X (G b) (G b₂) b₃ s d _ _ 𝔽 𝒟 S 𝒯 hX (by omega) (by omega) (by omega) (by omega)
    fun i => ⟨fun e => h0 ((σ i).toRingHom.injective (e.trans (map_zero _).symm)),
      fun e => h1 ((σ i).toRingHom.injective (e.trans (map_one _).symm))⟩
  obtain ⟨R⟩ := hR X b₄ s (frame_family_type d s S) 𝔽.Θ 𝒯.theta_coordinate_products hX (by omega)
    ((card_frame_family_le hdb qua_113 S).trans (by omega)) (house _ (by omega)) (𝔽.hΘ.2.trans (by omega))
    fun φ => fraction_field_image_mono hH hX (family φ).2 (by omega)
  by_cases hδ : aeval S₀.exists_embedding_tensor_retraction R.δ = 0
  · exact .inl ⟨R.δ, R.ne.1, (hS _ X (G b₄) (G' b) R.δ R.δ hX).1 R.small.2.1 (by omega), hδ⟩
  obtain ⟨𝓜, small, statement_proved_2, mem_valuation_subring_of_monic⟩ := hM X (G b₂) (G b₄) (G' b) s d 𝔽.Θ 𝒟 𝔽.roots_of_unity_eq_of_dist_lt_one 𝔽.conj S 𝒯 R hX (by omega)
    (by omega) fun φ => (family φ).1
  have hfac : (G b + d).factorial ≤ (G b + b).factorial := Nat.factorial_le (by omega)
  obtain ⟨L, _, _, _, σ', ϑ, Γ, point, func, mem, hconj, hprim⟩ := hP X (G b) (G b₄) (G' b) s d F x₀ σ S₀.exists_embedding_tensor_retraction 𝔽 S
    𝒯.theta_coordinate_products R 𝓜 hd (by omega) mem_valuation_subring_of_monic statement_proved_2 hδ (fun _ => rfl) rfl
  obtain ⟨g, A, gen, minor, frames⟩ := hQ X (G b₂) s d (integral_coordinates 𝔽.Θ) 𝒟 𝔽.roots_of_unity_eq_of_dist_lt_one 𝔽.conj S 𝒯 L Γ
    (𝓜.val Empty.elim S₀.exists_embedding_tensor_retraction ϑ) func (fun φ => ⟨(family φ).1, mem φ⟩) (specialized_root_pow_factorial_eq_one 𝔽) hprim (exists_integer_polynomial_in_conjugates 𝔽)
  rw [show (fun i => 𝓜.val Empty.elim S₀.exists_embedding_tensor_retraction ϑ (coordinate_frame i)) = fun i => σ' i x₀ from funext hconj] at gen frames
  refine .inr ⟨L, inferInstance, inferInstance, inferInstance, σ', _, ϑ, g, A, S, 𝓜, small, point, gen, minor,
    fun H eva_108 => ?_⟩
  obtain ⟨β, π, hfr, hph⟩ := frames H eva_108
  refine ⟨β, π, fun a => ?_, ?_⟩
  · rw [congrFun (congrFun mem_valuation_subring_of_monic.index.1 β) a]
    exact hfr a
  · rw [congrFun mem_valuation_subring_of_monic.index.2 β]
    exact hph

theorem integral_extension_condition_57 : algebraic_compatibility_condition := fun G _ hH hS hF hD hT hR hV hA hM hP hQ =>
  ⟨iteration_cutoff G, fun _ _ hG => bound_transfer_of_majorant hH hS hF hD hT hR hV hA hM hP hQ hG⟩

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
