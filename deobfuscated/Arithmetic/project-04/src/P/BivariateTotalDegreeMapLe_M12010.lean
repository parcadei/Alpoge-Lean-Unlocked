module
public import P.PolynomialOrderTransfer_M90796

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.DifferentialExactness.PolynomialCoefficients_3
open w_arith.exists_symplectic_action_with_shift.DifferentialExactness
open MvPolynomial MultivariatePolynomial_2 Ari_102.Pri_101.PolynomialElimination_2 w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial
open scoped TensorProduct

section weights
variable {σ τ R : Type} [CommRing R]

theorem weight_map_domain_2 (w : τ → ℕ) (f : σ → τ) (a : σ →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain f a) = Finsupp.weight (w ∘ f) a := by
  simp only [Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (h := fun i c => c • w i) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  rfl

theorem initial_monomial_relation {w : σ → ℕ} {N : ℕ} {a : σ →₀ ℕ} (h : Finsupp.weight w a ≤ N) (c : R) :
    weighted_polynomial_relation_1 w N (monomial a c) := fun b hb => by
  classical
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  exact h

theorem renamed_polynomial_weight_bound {w : τ → ℕ} (f : σ → τ) {N : ℕ} {P : MvPolynomial σ R} (h : weighted_polynomial_relation_1 (w ∘ f) N P) :
    weighted_polynomial_relation_1 w N (rename f P) := by
  rw [P.as_sum, map_sum]
  refine weighted_polynomial_relation_1.pol_100 fun b hb => ?_
  rw [rename_monomial]
  exact initial_monomial_relation (by rw [weight_map_domain_2]; exact h b hb) _

theorem weighted_relation_zero_weights (P : MvPolynomial σ R) : weighted_polynomial_relation_1 (0 : σ → ℕ) 0 P := fun a _ => by
  simp [Finsupp.weight_apply]

theorem unit_weight_relation_of_total_degree {D : ℕ} {P : MvPolynomial σ R} (h : P.totalDegree ≤ D) :
    weighted_polynomial_relation_1 (1 : σ → ℕ) D P := fun b hb => by
  have := (le_totalDegree hb).trans h
  simpa [Finsupp.weight_apply] using this
theorem bivariate_total_degree_map_le {S : Type} [CommRing S] (f : R →+* S) (P : MvPolynomial σ R) :
    (P.map f).totalDegree ≤ P.totalDegree := Finset.sup_mono (support_map_subset f P)

end weights

section lift
variable {K : Type} [Field K] {R G τ : Type} [CommRing R] [Algebra K R]

theorem exists_weighted_polynomial_relation (gen : G → R) (D κ : ℕ) (w : τ → ℕ) (configuration_set : MvPolynomial τ R)
    (hc : ∀ a, configuration_set.coeff a ∈ (restrictTotalDegree G K D).map (aeval gen).toLinearMap) (hw : weighted_polynomial_relation_1 w κ configuration_set) :
    ∃ R' : MvPolynomial (G ⊕ τ) K, weighted_polynomial_relation_1 (Sum.elim 1 0) D R' ∧ weighted_polynomial_relation_1 (Sum.elim 0 w) κ R' ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (y : τ → A),
        aeval (Sum.elim (fun x => f (gen x)) y) R' = eval₂ f.toRingHom y configuration_set := by
  choose L hL h_loc_16413 using fun a => Submodule.mem_map.1 (hc a)
  refine ⟨∑ a ∈ configuration_set.support, rename Sum.inl (L a) * rename Sum.inr (monomial a 1), ?_, ?_, ?_⟩
  · refine weighted_polynomial_relation_1.pol_100 fun a _ => ?_
    have h1 : weighted_polynomial_relation_1 (Sum.elim (1 : G → ℕ) (0 : τ → ℕ) ∘ Sum.inl) D (L a) := by
      rw [Sum.elim_comp_inl]
      exact unit_weight_relation_of_total_degree ((mem_restrictTotalDegree _ _ _).1 (hL a))
    have h2 : weighted_polynomial_relation_1 (Sum.elim (1 : G → ℕ) (0 : τ → ℕ) ∘ Sum.inr) 0 (monomial a (1 : K)) := by
      rw [Sum.elim_comp_inr]
      exact weighted_relation_zero_weights _
    simpa using (renamed_polynomial_weight_bound Sum.inl h1).mul (renamed_polynomial_weight_bound Sum.inr h2)
  · refine weighted_polynomial_relation_1.pol_100 fun a ha => ?_
    have h1 : weighted_polynomial_relation_1 (Sum.elim (0 : G → ℕ) w ∘ Sum.inl) 0 (L a) := by
      rw [Sum.elim_comp_inl]
      exact weighted_relation_zero_weights _
    have h2 : weighted_polynomial_relation_1 (Sum.elim (0 : G → ℕ) w ∘ Sum.inr) κ (monomial a (1 : K)) := by
      rw [Sum.elim_comp_inr]
      exact initial_monomial_relation (hw a ha) _
    simpa using (renamed_polynomial_weight_bound Sum.inl h1).mul (renamed_polynomial_weight_bound Sum.inr h2)
  · intro A _ _ f y
    rw [eval₂_eq, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, aeval_rename, aeval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr, aeval_monomial, map_one,
      one_mul, ← comp_aeval_apply, ← h_loc_16413 a]
    rfl
end lift

section level
variable {p : ℕ} [Fact p.Prime]

theorem truncate_out {S : Type} [CommRing S] {n : ℕ} (x : TruncatedWittVector p n S) :
    WittVector.truncate n x.out = x :=
  TruncatedWittVector.truncateFun_out x

theorem out_coeff_zero {S : Type} [CommRing S] {m : ℕ} (x : TruncatedWittVector p (m + 1) S) :
    x.out.coeff 0 = x.coeff 0 := by
  simpa using TruncatedWittVector.coeff_out x 0

theorem truncate_coeff_zero {S : Type} [CommRing S] {m : ℕ} (x : WittVector p S) :
    (WittVector.truncate (m + 1) x).coeff 0 = x.coeff 0 := by
  rw [WittVector.coeff_truncate]
  rfl

variable (p) in
def constant_degree_atlas (S : Type) [CommRing S] (m : ℕ) : TruncatedWittVector p (m + 1) S →+* S where
  toFun x := x.coeff 0
  map_one' := by
    rw [← map_one (WittVector.truncate (p := p) (R := S) (m + 1)), truncate_coeff_zero, WittVector.one_coeff_zero]
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) x
    obtain ⟨b, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) y
    rw [← map_mul, truncate_coeff_zero, truncate_coeff_zero, truncate_coeff_zero, WittVector.mul_coeff_zero]
  map_zero' := TruncatedWittVector.coeff_zero p (m + 1) S 0
  map_add' x y := by
    obtain ⟨a, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) x
    obtain ⟨b, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) y
    rw [← map_add, truncate_coeff_zero, truncate_coeff_zero, truncate_coeff_zero, WittVector.add_coeff_zero]
end level

section frames
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
variable {Λ 𝒜 G B : Type} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] [Algebra Λ K] {s g ρ : ℕ}

variable (K) in
abbrev edge_change_aut : 𝒜 →ₐ[Λ] K ⊗[Λ] 𝒜 := Algebra.TensorProduct.includeRight

theorem eval_map_base_change {ν : Type} (y : ν → 𝒜) (P : MvPolynomial ν Λ) :
    eval₂ ((algebraMap K (K ⊗[Λ] 𝒜)).comp (algebraMap Λ K)) (fun i => edge_change_aut (Λ := Λ) K (y i)) P = edge_change_aut K (aeval y P) := by
  rw [comp_aeval_apply, aeval_def]
  congr 1

theorem aeval_base_change {ν : Type} (y : ν → 𝒜) (P : MvPolynomial ν Λ) :
    aeval (fun i => edge_change_aut (Λ := Λ) K (y i)) (P.map (algebraMap Λ K)) = edge_change_aut K (aeval y P) := by
  rw [aeval_def, eval₂_map, eval_map_base_change]

theorem evaluation_edge_change (σ : Λ →+* WittVector p K) (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0) {ν : Type}
    (y : ν → 𝒜) (P : MvPolynomial ν Λ) :
    aeval_ad_mul_vec_eq_zero_descends p K (fun i => edge_change_aut (Λ := Λ) K (y i)) (P.map σ) = edge_change_aut K (aeval y P) := by
  rw [aeval_ad_mul_vec_eq_zero_descends, eval₂_map, ← eval_map_base_change]
  congr 1
  exact RingHom.ext fun c => by
    show algebraMap K (K ⊗[Λ] 𝒜) ((σ c).coeff 0) = algebraMap K (K ⊗[Λ] 𝒜) (algebraMap Λ K c)
    rw [hσ]

theorem generator_frame_edge_change (M : InvertibleGeneratorFrames Λ 𝒜 s g ρ G B) (β : B) :
    (fun o : Option (Fin s) => o.elim (edge_change_aut (Λ := Λ) K (M.gen (M.fr (M.par β) (M.pos β))))
      fun i => edge_change_aut (Λ := Λ) K (M.gen (M.fr β i))) =
      fun o => edge_change_aut (Λ := Λ) K (M.gen (o.elim (M.fr (M.par β) (M.pos β)) (M.fr β))) := by
  funext o
  cases o <;> rfl

def frame_pole_data_of_generators (M : InvertibleGeneratorFrames Λ 𝒜 s g ρ G B) (σ : Λ →+* WittVector p K) (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0)
    {H : ℕ} (Φ : PolynomialGrowthFiltration K (K ⊗[Λ] 𝒜) s H) (hgen : ∀ x, edge_change_aut K (M.gen x) ∈ Φ.F 1) : FramePoleData p K Φ g B where
  ξ β i := edge_change_aut K (M.gen (M.fr β i))
  coordinate_values β i := edge_change_aut K (M.gen (M.fr' β i))
  inv β i := ⟨by rw [← map_mul, M.inv, map_one], hgen _, hgen _⟩
  root := M.root
  par := M.par
  rk := M.rk
  algebraic_of_affine_coordinates := M.algebraic_of_affine_coordinates
  adjoin_bound_of_root := M.adjoin_bound_of_root
  pos := M.pos
  E β h :=
    { i₀ := M.pos β
      P := (M.P β).map σ
      u := edge_change_aut K (M.gen (M.u β))
      u' := edge_change_aut K (M.gen (M.u' β))
      deg := (bivariate_total_degree_map_le _ _).trans_lt (M.deg β)
      mem := ⟨hgen _, fun _ => hgen _, hgen _, hgen _⟩
      zero := by rw [generator_frame_edge_change, evaluation_edge_change σ hσ, (M.rel β h).1, map_zero]
      hu := by rw [generator_frame_edge_change, pderiv_map, evaluation_edge_change σ hσ, ← map_mul, (M.rel β h).2.1, map_one]
      hu' := by rw [generator_frame_edge_change, pderiv_map, evaluation_edge_change σ hσ, ← map_mul, (M.rel β h).2.2, map_one] }
  step β h := ⟨(M.step β h).1, rfl, fun i hi => by simp only [(M.step β h).2 i hi]⟩
  jac β := edge_change_aut K (M.jac β)
  root_mul_prod_inverse_eq_one := by rw [M.root_mul_prod_inverse_eq_one, map_one]
  gen_prod_eq_neg_parent β h := by
    have key : M.jac β = M.jac (M.par β) * -(M.gen (M.u β) *
        aeval (fun o : Option (Fin s) => M.gen (o.elim (M.fr (M.par β) (M.pos β)) (M.fr β)))
          (pderiv (some (M.pos β)) (M.P β))) := by
      linear_combination (-M.jac β) * (M.rel β h).2.2 +
        aeval (fun o : Option (Fin s) => M.gen (o.elim (M.fr (M.par β) (M.pos β)) (M.fr β)))
          (pderiv (some (M.pos β)) (M.P β)) * M.gen_prod_eq_neg_parent β h
    show edge_change_aut K (M.jac β) = edge_change_aut K (M.jac (M.par β)) * -(edge_change_aut K (M.gen (M.u β)) *
      aeval_ad_mul_vec_eq_zero_descends p K (fun o : Option (Fin s) => o.elim (edge_change_aut K (M.gen (M.fr (M.par β) (M.pos β))))
        fun i => edge_change_aut K (M.gen (M.fr β i))) (pderiv (some (M.pos β)) ((M.P β).map σ)))
    rw [generator_frame_edge_change, pderiv_map, evaluation_edge_change σ hσ, key, map_mul, map_neg, map_mul]

theorem lift_equiv_apply_base_change (S : Type) [CommRing S] [Algebra K S] [Algebra Λ S] [IsScalarTower Λ K S]
    (φ : 𝒜 →ₐ[Λ] S) (a : 𝒜) : AlgHom.liftEquiv Λ K 𝒜 S φ (edge_change_aut K a) = φ a := by
  show AlgHom.liftEquiv Λ K 𝒜 S φ ((1 : K) ⊗ₜ[Λ] a) = φ a
  rw [AlgHom.liftEquiv_tmul, one_smul]

def character_extension (σ : Λ →+* WittVector p K) (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0) (S : Type)
    [CommRing S] [Algebra K S] [Algebra Λ S] [IsScalarTower Λ K S] (m : ℕ)
    (χ : 𝒜 →+* TruncatedWittVector p (m + 1) S)
    (hχ : ∀ c, χ (algebraMap Λ 𝒜 c) = WittVector.truncate (m + 1) (WittVector.map (algebraMap K S) (σ c))) :
    𝒜 →ₐ[Λ] S :=
  { (constant_degree_atlas p S m).comp χ with
    commutes' := fun c => by
      show constant_degree_atlas p S m (χ (algebraMap Λ 𝒜 c)) = algebraMap Λ S c
      rw [hχ, IsScalarTower.algebraMap_apply Λ K S, hσ]
      exact (truncate_coeff_zero _).trans (WittVector.map_coeff _ _ _) }

def filtered_witt_construction (M : InvertibleGeneratorFrames Λ 𝒜 s g ρ G B) (σ : Λ →+* WittVector p K) (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0)
    {H : ℕ} (Φ : PolynomialGrowthFiltration K (K ⊗[Λ] 𝒜) s H) (hgen : ∀ x, edge_change_aut K (M.gen x) ∈ Φ.F 1) (m : ℕ) (S : Type) [CommRing S]
    [Algebra K S] [Algebra Λ S] [IsScalarTower Λ K S] (χ : 𝒜 →+* TruncatedWittVector p (m + 1) S)
    (hχ : ∀ c, χ (algebraMap Λ 𝒜 c) = WittVector.truncate (m + 1) (WittVector.map (algebraMap K S) (σ c))) :
    (frame_pole_data_of_generators M σ hσ Φ hgen).WittCoordinateLift p K m S where
  f := AlgHom.liftEquiv Λ K 𝒜 S (character_extension σ hσ S m χ hχ)
  x β i := (χ (M.gen (M.fr β i))).out
  norm_kronecker_eq_mul β i := by
    rw [out_coeff_zero]
    exact (lift_equiv_apply_base_change (K := K) S (character_extension σ hσ S m χ hχ) (M.gen (M.fr β i))).symm
  sta_101 β hβ i hi j _ := by
    show (χ (M.gen (M.fr (M.par β) i))).out.coeff j = (χ (M.gen (M.fr β i))).out.coeff j
    rw [(M.step β hβ).2 i hi]
  rel β h j hj := by
    have h2 : (⇑(WittVector.truncate (m + 1)) ∘ fun o : Option (Fin s) =>
        o.elim ((χ (M.gen (M.fr (M.par β) (M.pos β)))).out) fun i => (χ (M.gen (M.fr β i))).out) =
        ⇑χ ∘ fun o => M.gen (o.elim (M.fr (M.par β) (M.pos β)) (M.fr β)) := by
      funext o
      cases o <;> exact truncate_out _
    have h1 : (WittVector.truncate (m + 1)).comp ((MultivariatePolynomial_2.algebraic_relation_of_cofinite_specializations p K S).comp σ) = χ.comp (algebraMap Λ 𝒜) :=
      RingHom.ext fun c => (hχ c).symm
    have ht : WittVector.truncate (m + 1) (witt_polynomial_eval p K (fun o : Option (Fin s) =>
        o.elim ((χ (M.gen (M.fr (M.par β) (M.pos β)))).out) fun i => (χ (M.gen (M.fr β i))).out)
        ((M.P β).map σ)) = 0 := by
      rw [witt_polynomial_eval, eval₂_map, eval₂_comp_left, h1, h2, ← eval₂_comp_left, ← aeval_def, (M.rel β h).1, map_zero]
    have := congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩) ht
    rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero] at this
    exact this

theorem coordinate_map_eq_restrict_degree (M : InvertibleGeneratorFrames Λ 𝒜 s g ρ G B) (σ : Λ →+* WittVector p K)
    (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0) {H : ℕ} (Φ : PolynomialGrowthFiltration K (K ⊗[Λ] 𝒜) s H)
    (hΦ : ∀ D, Φ.F D = (restrictTotalDegree G K D).map (aeval fun x => edge_change_aut K (M.gen x)).toLinearMap)
    (hgen : ∀ x, edge_change_aut K (M.gen x) ∈ Φ.F 1) {l m D κ κ' : ℕ} (Q : Pol_101 K fun _ : Fin s => m + 1)
    (q : GradedVanishingFiltration (K ⊗[Λ] 𝒜) s m) (β : B) {e : Fin s → ℤ} {ε N : ℕ}
    (hQ : ∀ (A : Type) [CommRing A] [Algebra K A] (z : (frame_pole_data_of_generators M σ hσ Φ hgen).WittCoordinateLift p K m A),
      Ari_102.Pri_101.PolynomialElimination_2.ev K _ (z.x (frame_pole_data_of_generators M σ hσ Φ hgen).root) Q =
        z.f ((frame_pole_data_of_generators M σ hσ Φ hgen).jac β * ∏ i, (frame_pole_data_of_generators M σ hσ Φ hgen).ξ β i) ^ (l * p ^ m) *
          eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff (v.2 + 1) *
            z.f ((frame_pole_data_of_generators M σ hσ Φ hgen).coordinate_values β v.1) ^ p ^ (v.2 + 1 : ℕ)) q)
    (hCF : graded_vanishing_condition p K (Φ.F D) κ q e ε N) (hκ : κ ≤ κ') : M.atlas_exponent_condition p K σ l m D κ' Q β e ε N := by
  obtain ⟨configuration_set, h_le_7125, h_loc_17074, h_arg_4814⟩ := hCF
  obtain ⟨R', h_arg_13663, h_arg_9156, h_arg_9227⟩ := exists_weighted_polynomial_relation (fun x => edge_change_aut K (M.gen x)) D κ (indexed_monomial_value p) configuration_set
    (fun a => hΦ D ▸ h_le_7125 a) h_loc_17074
  refine ⟨R', h_arg_13663, h_arg_9156.mono hκ, ?_⟩
  intro S _ _ χ u u' t hχ hu ht hx
  letI : Algebra Λ S := ((algebraMap K S).comp (algebraMap Λ K)).toAlgebra
  haveI : IsScalarTower Λ K S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let z := filtered_witt_construction M σ hσ Φ hgen m S χ hχ
  have hf : ∀ a, z.f (edge_change_aut K a) = (χ a).coeff 0 := fun a =>
    lift_equiv_apply_base_change (K := K) S (character_extension σ hσ S m χ hχ) a
  have hinv : ∀ i, ((χ (M.gen (M.fr β i))).out).coeff 0 * z.f (edge_change_aut K (M.gen (M.fr' β i))) = 1 := fun i => by
    rw [out_coeff_zero, hf]
    show constant_degree_atlas p S m (χ _) * constant_degree_atlas p S m (χ _) = 1
    rw [← map_mul, ← map_mul, M.inv, map_one, map_one]
  have hxj : ∀ i, ∀ j ≤ m, ((χ (M.gen (M.fr β i))).out * u ^ (-e i).toNat).coeff j =
      (u ^ (e i).toNat * u' i).coeff j := fun i j hj => by
    have h := congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩)
      (show WittVector.truncate (m + 1) ((χ (M.gen (M.fr β i))).out * u ^ (-e i).toNat) =
        WittVector.truncate (m + 1) (u ^ (e i).toNat * u' i) by rw [map_mul, map_pow, truncate_out, hx i])
    rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h
  have h_loc_84 := h_arg_4814 S z.f (fun i => (χ (M.gen (M.fr β i))).out) u' u
    (fun i => z.f (edge_change_aut K (M.gen (M.fr' β i)))) t hinv hu ht hxj
  have h_loc_10227 : z.f ((frame_pole_data_of_generators M σ hσ Φ hgen).jac β * ∏ i, (frame_pole_data_of_generators M σ hσ Φ hgen).ξ β i) = (χ (M.exists_scaled_comparison_maps β)).coeff 0 := by
    rw [← hf]
    show z.f (edge_change_aut K (M.jac β) * ∏ i, edge_change_aut K (M.gen (M.fr β i))) = z.f (edge_change_aut K (M.jac β * ∏ i, M.gen (M.fr β i)))
    rw [map_mul (edge_change_aut K), map_prod]
  have h_loc_12673 : Ari_102.Pri_101.PolynomialElimination_2.ev K _ (fun i => (χ (M.gen (M.fr M.root i))).out) Q =
      (χ (M.exists_scaled_comparison_maps β)).coeff 0 ^ (l * p ^ m) * eval₂ z.f.toRingHom (fun v => ((χ (M.gen (M.fr β v.1))).out).coeff (v.2 + 1) *
        z.f (edge_change_aut K (M.gen (M.fr' β v.1))) ^ p ^ (v.2 + 1 : ℕ)) q := by
    rw [← h_loc_10227]
    exact hQ S z
  have hG : (fun a => (χ (M.gen a)).coeff 0) = fun a => z.f (edge_change_aut K (M.gen a)) := funext fun a => (hf _).symm
  rw [h_loc_12673, hG, h_arg_9227 S z.f (witt_coordinate_assignment p u u' t), ← h_loc_84]
  ring

end frames

theorem _root_.w_arith.exists_symplectic_action_with_shift.DifferentialExactness.prime_char_polynomial_relation : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], specialization_of_order_transfer_and_extension p K := by
  intro p _ K _ _ h_arg_8497 h_loc_22327 h_loc_23296 h_arg_12710 h_arg_3252 Λ 𝒜 G B _ _ _ _ _ s g ρ l c' M σ hs hl hc'
  letI : Algebra Λ K := ((WittVector.constantCoeff (p := p) (R := K)).comp σ).toAlgebra
  have hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0 := fun _ => rfl
  have hg : 0 < g := Nat.lt_of_le_of_lt (Nat.zero_le _) (M.deg M.root)
  obtain ⟨Φ, hΦ⟩ := h_arg_3252 s g ρ (K ⊗[Λ] 𝒜) G (fun i => edge_change_aut K (M.gen (M.fr M.root i))) (fun x => edge_change_aut K (M.gen x))
    (M.δ.map (algebraMap Λ K)) (fun a => edge_change_aut K (M.ω a)) (by rw [M.pow_zero_eq, map_one])
    (by rw [aeval_base_change]; exact M.polynomial_eq_2.1.map _)
    ((bivariate_total_degree_map_le _ _).trans M.polynomial_eq_2.2) hg (fun x a => by
      obtain ⟨μ, hμ, heq⟩ := M.table x a
      refine ⟨fun b => (μ b).map (algebraMap Λ K),
        fun b => (bivariate_total_degree_map_le _ _).trans (hμ b), ?_⟩
      simp only [aeval_base_change]
      rw [← map_mul, ← map_mul, heq, map_sum]
      simp only [map_mul])
  have hgen : ∀ x, edge_change_aut K (M.gen x) ∈ Φ.F 1 := fun x => by
    rw [hΦ]
    exact ⟨X x, (mem_restrictTotalDegree _ _ _).2 (by rw [totalDegree_X]), by simp⟩
  obtain ⟨Q, q, h_ne_zero_368, h_le_3407, hq, exi_115⟩ := h_arg_8497 s g ((ρ + 1) * g ^ s) l c' B (K ⊗[Λ] 𝒜) Φ (frame_pole_data_of_generators M σ hσ Φ hgen) hs hg
    (by positivity) hl hc'
  refine ⟨Q, h_ne_zero_368, h_le_3407, fun β => ?_⟩
  obtain ⟨hqc, hqW, h_le_7266⟩ := hq β
  have h_loc_15145 := fun (A : Type) [CommRing A] [Algebra K A] (z : (frame_pole_data_of_generators M σ hσ Φ hgen).WittCoordinateLift p K (2 ^ l) A) => exi_115 A z β
  refine ⟨coordinate_map_eq_restrict_degree M σ hσ Φ hΦ hgen Q (q β) β h_loc_15145 (h_loc_22327 _ s _ _ _ (q β) hqc hqW) ?_,
    fun e he => ?_, fun e => coordinate_map_eq_restrict_degree M σ hσ Φ hΦ hgen Q (q β) β h_loc_15145
      (h_arg_12710 _ s _ _ _ (q β) hqc hqW e) ?_⟩
  · nlinarith [Nat.zero_le ((2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l)]
  · obtain ⟨i₀, hi₀⟩ := he
    have h := h_loc_23296 _ s _ _ _ (q β) hqc hqW e i₀ _ hi₀ (h_le_7266 e i₀)
    have stable_subspace_of_commuting_span : ∀ a b c : ℕ, min (a * c) (b * c) = min a b * c := fun a b c => by
      rcases le_total a b with hab | hab
      · rw [min_eq_left hab, min_eq_left (Nat.mul_le_mul_right c hab)]
      · rw [min_eq_right hab, min_eq_right (Nat.mul_le_mul_right c hab)]
    rw [stable_subspace_of_commuting_span] at h
    exact coordinate_map_eq_restrict_degree M σ hσ Φ hΦ hgen Q (q β) β h_loc_15145 h (le_of_eq (by ring))
  · nlinarith [Nat.zero_le ((2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l)]

end w_arith.exists_symplectic_action_with_shift.DifferentialExactness.PolynomialCoefficients_3
