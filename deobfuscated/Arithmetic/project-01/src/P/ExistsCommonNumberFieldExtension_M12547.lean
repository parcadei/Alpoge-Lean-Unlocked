module
public import P.PlaneInterpolationBound_M04514

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g M : ℕ}

section Matching

open CategoryTheory AlgebraicGeometry

variable {K : Type} [Field K] {A : AbelianVariety_1 K} {σ : K →+* ℂ} {L : Type} [Field L]
  {i : L →+* ℂ} {τ : Matrix (Fin A.dim) (Fin A.dim) ℂ} [(period_relation_ideal L i τ M).IsPrime]
  {ψ : (Fin A.dim → ℂ) → A.poi_100 σ}

variable (M A i τ ψ) in
def coordinate_field_compatibility (f : A.coordinate_field_of_two_families) (x : period_quotient M L i τ) : Prop :=
  ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty → ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧
    ∃ h : (Fin A.dim → ℂ) → ℂ, A.is_coordinate_pullback ψ f h V ∧ represents_on_set M i τ x h V

variable {f f' : A.coordinate_field_of_two_families} {x x' : period_quotient M L i τ}

theorem coordinate_field_compatibility.eq (h_loc_17868 : dedekind_extension_condition_8) (hτ : Siegel_1 τ)
    (hx : coordinate_field_compatibility M A i τ ψ f x) (hx' : coordinate_field_compatibility M A i τ ψ f x') : x = x' := by
  obtain ⟨V, -, hV, eva_108, h, hf, hc⟩ := hx Set.univ isOpen_univ Set.univ_nonempty
  obtain ⟨V', h_le_4693, hV', hne', h', hf', hc'⟩ := hx' V hV eva_108
  exact ((hc.mono h_le_4693).congr ((hf.mono A ψ h_le_4693).plane_interpolation_bound A ψ hf')).eq h_loc_17868 hτ hV' hne' hc'

theorem coordinate_field_compatibility.add (hx : coordinate_field_compatibility M A i τ ψ f x) (hx' : coordinate_field_compatibility M A i τ ψ f' x') :
    coordinate_field_compatibility M A i τ ψ (f + f') (x + x') := by
  intro V₀ h_ne_zero_1096 h_ne_188
  obtain ⟨V, h_arg_6409, hV, eva_108, h, hf, hc⟩ := hx V₀ h_ne_zero_1096 h_ne_188
  obtain ⟨V', h_le_4693, hV', hne', h', hf', hc'⟩ := hx' V hV eva_108
  exact ⟨V', h_le_4693.trans h_arg_6409, hV', hne', h + h', (hf.mono A ψ h_le_4693).add A ψ hf',
    (hc.mono h_le_4693).add hne' hc'⟩

theorem coordinate_field_compatibility.mul (hx : coordinate_field_compatibility M A i τ ψ f x) (hx' : coordinate_field_compatibility M A i τ ψ f' x') :
    coordinate_field_compatibility M A i τ ψ (f * f') (x * x') := by
  intro V₀ h_ne_zero_1096 h_ne_188
  obtain ⟨V, h_arg_6409, hV, eva_108, h, hf, hc⟩ := hx V₀ h_ne_zero_1096 h_ne_188
  obtain ⟨V', h_le_4693, hV', hne', h', hf', hc'⟩ := hx' V hV eva_108
  exact ⟨V', h_le_4693.trans h_arg_6409, hV', hne', h * h', (hf.mono A ψ h_le_4693).mul A ψ hf',
    (hc.mono h_le_4693).mul hc'⟩

theorem coordinate_compatibility_algebra_map [Algebra K L] (h_arg_3681 : i.comp (algebraMap K L) = σ) (k : K) :
    coordinate_field_compatibility M A i τ ψ (algebraMap K A.coordinate_field_of_two_families k) (algebraMap L _ (algebraMap K L k)) :=
  fun V₀ h_ne_zero_1096 h_ne_188 => ⟨V₀, subset_rfl, h_ne_zero_1096, h_ne_188, fun _ => σ k, A.coordinate_pullback_of_constant_embedding ψ k V₀,
    (represents_algebra_map M i τ (algebraMap K L k) V₀).congr fun z _ => by rw [← h_arg_3681]; rfl⟩

theorem coordinate_field_compatibility.exists_common_number_field_extension : ∀ (m : ℕ) (f : Fin m → A.coordinate_field_of_two_families)
    (x : Fin m → period_quotient M L i τ), (∀ k, coordinate_field_compatibility M A i τ ψ (f k) (x k)) →
    ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty → ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧
      ∃ h : Fin m → (Fin A.dim → ℂ) → ℂ,
        ∀ k, A.is_coordinate_pullback ψ (f k) (h k) V ∧ represents_on_set M i τ (x k) (h k) V := by
  intro m
  induction m with
  | zero =>
    intro f x _ V₀ h_ne_zero_1096 h_ne_188
    exact ⟨V₀, subset_rfl, h_ne_zero_1096, h_ne_188, fun _ _ => 0, fun k => k.elim0⟩
  | succ m ih =>
    intro f x hx V₀ h_ne_zero_1096 h_ne_188
    obtain ⟨V, h_arg_6409, hV, eva_108, h, hh⟩ :=
      ih (fun k => f k.castSucc) (fun k => x k.castSucc) (fun k => hx _) V₀ h_ne_zero_1096 h_ne_188
    obtain ⟨V', h_le_4693, hV', hne', h', hf', hc'⟩ := hx (Fin.last m) V hV eva_108
    refine ⟨V', h_le_4693.trans h_arg_6409, hV', hne', Fin.lastCases h' h, fun k => ?_⟩
    induction k using Fin.lastCases with
    | last => simpa only [Fin.lastCases_last] using ⟨hf', hc'⟩
    | cast k =>
      simpa only [Fin.lastCases_castSucc] using ⟨(hh k).1.mono A ψ h_le_4693, (hh k).2.mono h_le_4693⟩

variable (M A i τ ψ) in
def prime_coordinate_condition_1 (x : period_quotient M L i τ) : Prop :=
  ∃ (n : ℕ) (a : Fin n → L) (f : Fin n → A.coordinate_field_of_two_families),
    ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty → ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧
      ∃ h : Fin n → (Fin A.dim → ℂ) → ℂ, (∀ k, A.is_coordinate_pullback ψ (f k) (h k) V) ∧
        represents_on_set M i τ x (fun z => ∑ k, i (a k) * h k z) V

theorem coordinate_condition_of_scalar (ℓ : L) : prime_coordinate_condition_1 M A i τ ψ (algebraMap L _ ℓ) :=
  ⟨1, fun _ => ℓ, fun _ => 1, fun V₀ h_ne_zero_1096 h_ne_188 => ⟨V₀, subset_rfl, h_ne_zero_1096, h_ne_188, fun _ _ => 1,
    fun _ => by simpa using A.coordinate_pullback_of_constant_embedding ψ (1 : K) V₀,
    (represents_algebra_map M i τ ℓ V₀).congr fun z _ => by simp⟩⟩

theorem prime_coordinate_condition_1.add (hx : prime_coordinate_condition_1 M A i τ ψ x) (hx' : prime_coordinate_condition_1 M A i τ ψ x') :
    prime_coordinate_condition_1 M A i τ ψ (x + x') := by
  obtain ⟨n, a, f, hf⟩ := hx
  obtain ⟨m, a', f', hf'⟩ := hx'
  refine ⟨n + m, Fin.append a a', Fin.append f f', fun V₀ h_ne_zero_1096 h_ne_188 => ?_⟩
  obtain ⟨V, h_arg_6409, hV, eva_108, h, hh, hc⟩ := hf V₀ h_ne_zero_1096 h_ne_188
  obtain ⟨V', h_le_4693, hV', hne', h', hh', hc'⟩ := hf' V hV eva_108
  refine ⟨V', h_le_4693.trans h_arg_6409, hV', hne', Fin.append h h', fun k => ?_, ?_⟩
  · induction k using Fin.addCases with
    | left k => simpa using (hh k).mono A ψ h_le_4693
    | right k => simpa using hh' k
  · refine ((hc.mono h_le_4693).add hne' hc').congr fun z _ => ?_
    simp [Fin.sum_univ_add]

theorem prime_coordinate_condition_1.mul (hx : prime_coordinate_condition_1 M A i τ ψ x) (hx' : prime_coordinate_condition_1 M A i τ ψ x') :
    prime_coordinate_condition_1 M A i τ ψ (x * x') := by
  obtain ⟨n, a, f, hf⟩ := hx
  obtain ⟨m, a', f', hf'⟩ := hx'
  let e : Fin n × Fin m ≃ Fin (n * m) := finProdFinEquiv
  refine ⟨n * m, fun q => a (e.symm q).1 * a' (e.symm q).2,
    fun q => f (e.symm q).1 * f' (e.symm q).2, fun V₀ h_ne_zero_1096 h_ne_188 => ?_⟩
  obtain ⟨V, h_arg_6409, hV, eva_108, h, hh, hc⟩ := hf V₀ h_ne_zero_1096 h_ne_188
  obtain ⟨V', h_le_4693, hV', hne', h', hh', hc'⟩ := hf' V hV eva_108
  refine ⟨V', h_le_4693.trans h_arg_6409, hV', hne', fun q z => h (e.symm q).1 z * h' (e.symm q).2 z,
    fun q => ((hh _).mono A ψ h_le_4693).mul A ψ (hh' _), ?_⟩
  refine ((hc.mono h_le_4693).mul hc').congr fun z _ => ?_
  show (∑ k, i (a k) * h k z) * (∑ l, i (a' l) * h' l z) =
    ∑ q, i (a (e.symm q).1 * a' (e.symm q).2) * (h (e.symm q).1 z * h' (e.symm q).2 z)
  rw [show (∑ q, i (a (e.symm q).1 * a' (e.symm q).2) * (h (e.symm q).1 z * h' (e.symm q).2 z)) =
      ∑ p : Fin n × Fin m, i (a p.1 * a' p.2) * (h p.1 z * h' p.2 z) from
    e.symm.sum_comp (fun p : Fin n × Fin m => i (a p.1 * a' p.2) * (h p.1 z * h' p.2 z)),
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [map_mul]; ring

theorem theta_coordinate_aeval_condition {r : Der_100 A.dim M → period_quotient M L i τ}
    (hr : ∀ c, prime_coordinate_condition_1 M A i τ ψ (r c)) (P : MvPolynomial (Der_100 A.dim M) L) :
    prime_coordinate_condition_1 M A i τ ψ (aeval r P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using coordinate_condition_of_scalar (M := M) (A := A) (i := i) (τ := τ) (ψ := ψ) a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p c hp => simpa using hp.mul (hr c)

omit [(period_relation_ideal L i τ M).IsPrime] in
theorem exists_nonempty_open_subset (h_loc_17868 : dedekind_extension_condition_8) (hτ : Siegel_1 τ)
    {Q : MvPolynomial (Der_100 A.dim M) L} (hQ : Q ∉ period_relation_ideal L i τ M)
    {V₀ : Set (Fin A.dim → ℂ)} (h_ne_zero_1096 : IsOpen V₀) (h_ne_188 : V₀.Nonempty) :
    ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧ ∀ z ∈ V, eval_theta_polynomial i τ M Q z ≠ 0 := by
  have hcont : Continuous (eval_theta_polynomial i τ M Q) :=
    (differentiable_polynomial_eval_1 (fun c z => the_102 M τ z c)
      (fun c => ComplexDifferentialRank.differentiable_theta_value hτ.2 c) (map i Q)).continuous
  refine ⟨V₀ ∩ {z | eval_theta_polynomial i τ M Q z ≠ 0}, Set.inter_subset_left,
    h_ne_zero_1096.inter (isOpen_ne_fun hcont continuous_const), ?_, fun z hz => hz.2⟩
  by_contra hcon
  apply hQ
  refine theta_relation_of_open_vanishing_1 h_loc_17868 i hτ Q h_ne_zero_1096 h_ne_188 fun z hz => ?_
  by_contra hz'
  exact hcon ⟨z, hz, hz'⟩

theorem exists_local_coordinate_expansion (h_loc_17868 : dedekind_extension_condition_8) (hτ : Siegel_1 τ) (hM : 0 < M)
    (h_loc_13536 : X (standard_derivation_conditions hM) ∉ period_relation_ideal L i τ M) {c : Der_100 A.dim M}
    (extended_function_family : ∃ (n : ℕ) (a : Fin n → L) (f : Fin n → A.coordinate_field_of_two_families),
      ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty →
        ∃ (h : Fin n → (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧ IsOpen V ∧
          V.Nonempty ∧ (∀ k, A.is_coordinate_pullback ψ (f k) (h k) V) ∧
          ∀ z ∈ V, theta_coordinate_of_period_matrix hM τ c z = ∑ k, i (a k) * h k z) :
    prime_coordinate_condition_1 M A i τ ψ
      (prime_coordinate_map M L i τ (X c) / prime_coordinate_map M L i τ (X (standard_derivation_conditions hM))) := by
  obtain ⟨n, a, f, extended_function_family⟩ := extended_function_family
  refine ⟨n, a, f, fun V₀ h_ne_zero_1096 h_ne_188 => ?_⟩
  obtain ⟨W, h_arg_14005, hW, h_arg_9676, h_ne_zero_699⟩ := exists_nonempty_open_subset (A := A) h_loc_17868 hτ h_loc_13536 h_ne_zero_1096 h_ne_188
  obtain ⟨h, V, hVW, hV, eva_108, hf, hrel⟩ := extended_function_family W hW h_arg_9676
  refine ⟨V, hVW.trans h_arg_14005, hV, eva_108, h, hf, X c, X (standard_derivation_conditions hM), rfl,
    fun z hz => ⟨h_ne_zero_699 z (hVW hz), ?_⟩⟩
  show ∑ k, i (a k) * h k z = _
  rw [← hrel z hz]
  simp [theta_coordinate_of_period_matrix]

variable (M A i τ ψ) in
def simultaneous_coordinate_condition {m : ℕ} (x : Fin m → period_quotient M L i τ) : Prop :=
  ∃ (n : ℕ) (a : Fin m → Fin n → L) (f : Fin n → A.coordinate_field_of_two_families),
    ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty → ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧
      ∃ h : Fin n → (Fin A.dim → ℂ) → ℂ, (∀ k, A.is_coordinate_pullback ψ (f k) (h k) V) ∧
        ∀ j, represents_on_set M i τ (x j) (fun z => ∑ k, i (a j k) * h k z) V

theorem simultaneous_coordinates_of_pointwise : ∀ (m : ℕ) (x : Fin m → period_quotient M L i τ),
    (∀ j, prime_coordinate_condition_1 M A i τ ψ (x j)) → simultaneous_coordinate_condition M A i τ ψ x := by
  intro m
  induction m with
  | zero =>
    intro x _
    exact ⟨0, fun j => j.elim0, Fin.elim0, fun V₀ h_ne_zero_1096 h_ne_188 =>
      ⟨V₀, subset_rfl, h_ne_zero_1096, h_ne_188, Fin.elim0, fun k => k.elim0, fun j => j.elim0⟩⟩
  | succ m ih =>
    intro x hx
    obtain ⟨n, a, f, hf⟩ := ih (fun j => x j.castSucc) (fun j => hx _)
    obtain ⟨n', a', f', hf'⟩ := hx (Fin.last m)
    refine ⟨n + n', Fin.lastCases (Fin.append 0 a') (fun j => Fin.append (a j) 0),
      Fin.append f f', fun V₀ h_ne_zero_1096 h_ne_188 => ?_⟩
    obtain ⟨V, h_arg_6409, hV, eva_108, h, hh, hc⟩ := hf V₀ h_ne_zero_1096 h_ne_188
    obtain ⟨V', h_le_4693, hV', hne', h', hh', hc'⟩ := hf' V hV eva_108
    refine ⟨V', h_le_4693.trans h_arg_6409, hV', hne', Fin.append h h', fun k => ?_, fun j => ?_⟩
    · induction k using Fin.addCases with
      | left k => simpa using (hh k).mono A ψ h_le_4693
      | right k => simpa using hh' k
    · induction j using Fin.lastCases with
      | last => exact hc'.congr fun z _ => by simp [Fin.sum_univ_add]
      | cast j => exact ((hc j).mono h_le_4693).congr fun z _ => by simp [Fin.sum_univ_add]

end Matching

theorem homogeneous_eval_div {ι R F : Type} [Field R] [Field F] [Algebra R F]
    (ρ : MvPolynomial ι R →ₐ[R] F) {c₀ : ι} (h₀ : ρ (X c₀) ≠ 0) {P : MvPolynomial ι R} {e : ℕ}
    (hP : P.IsHomogeneous e) : ρ P / ρ (X c₀) ^ e = aeval (fun c => ρ (X c) / ρ (X c₀)) P := by
  have hρ : ρ P = aeval (fun c => ρ (X c)) P := by
    conv_lhs => rw [MvPolynomial.aeval_unique ρ]
    rfl
  rw [hρ, aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ k ∈ d.support, d k = e := by
    have := hP (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [mul_div_assoc]
  congr 1
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]

theorem polynomial_coordinate_representation {ι L : Type} [Field L] (i : L →+* ℂ) (P Q : MvPolynomial ι ℂ) {e : ℕ}
    (hP : P.IsHomogeneous e) (hQ : Q.IsHomogeneous e) :
    ∃ (m : ℕ) (w : Fin m → ℂ) (IsScaledOrthogonalProjection h_arg_8582 : Fin m → MvPolynomial ι L),
      (letI := i.toAlgebra; LinearIndependent L w) ∧ (∀ j, (IsScaledOrthogonalProjection j).IsHomogeneous e) ∧
      (∀ j, (h_arg_8582 j).IsHomogeneous e) ∧ (∀ x : ι → ℂ, eval x P = ∑ j, w j * eval x (map i (IsScaledOrthogonalProjection j))) ∧
      ∀ x : ι → ℂ, eval x Q = ∑ j, w j * eval x (map i (h_arg_8582 j)) := by
  letI := i.toAlgebra
  classical
  let S : Finset ℂ := P.support.image (fun s => P.coeff s) ∪
    Q.support.image (fun s => Q.coeff s)
  let W := Submodule.span L (S : Set ℂ)
  let exists_approximation_of_norm_lt := Module.finBasis L W
  let cf : ℂ → Fin (Module.finrank L W) → L := fun γ j => if hγ : γ ∈ W then exists_approximation_of_norm_lt.repr ⟨γ, hγ⟩ j else 0
  have hcf : ∀ γ ∈ W, γ = ∑ j, i (cf γ j) * (exists_approximation_of_norm_lt j : ℂ) := by
    intro γ hγ
    have := congrArg Subtype.val (exists_approximation_of_norm_lt.sum_repr ⟨γ, hγ⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def,
      RingHom.algebraMap_toAlgebra] at this
    simp only [cf, dif_pos hγ]
    exact this.symm
  let mk : MvPolynomial ι ℂ → Fin (Module.finrank L W) → MvPolynomial ι L :=
    fun R j => ∑ s ∈ R.support, monomial s (cf (R.coeff s) j)
  have uniform_intermediate_valuation_condition_1 : ∀ R : MvPolynomial ι ℂ, R.IsHomogeneous e → ∀ j, (mk R j).IsHomogeneous e := by
    intro R hR j
    refine IsHomogeneous.sum _ _ _ fun s hs => ?_
    refine isHomogeneous_monomial _ ?_
    have := hR (mem_support_iff.1 hs)
    have h2 : ∑ k ∈ s.support, s k = e := by simpa [Finsupp.weight_apply, Finsupp.sum] using this
    exact h2
  have exi_115 : ∀ R : MvPolynomial ι ℂ, (∀ s ∈ R.support, R.coeff s ∈ W) →
      ∀ x : ι → ℂ, eval x R = ∑ j, (exists_approximation_of_norm_lt j : ℂ) * eval x (map i (mk R j)) := by
    intro R hR x
    simp only [mk, map_sum, map_monomial, eval_monomial, Finset.mul_sum]
    rw [Finset.sum_comm, eval_eq]
    refine Finset.sum_congr rfl fun s hs => ?_
    nth_rewrite 1 [hcf _ (hR s hs)]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finsupp.prod]
    ring
  refine ⟨_, fun j => exists_approximation_of_norm_lt j, mk P, mk Q,
    exists_approximation_of_norm_lt.linearIndependent.map' W.subtype (Submodule.ker_subtype W), uniform_intermediate_valuation_condition_1 P hP, uniform_intermediate_valuation_condition_1 Q hQ,
    exi_115 P fun s hs => Submodule.subset_span ?_, exi_115 Q fun s hs => Submodule.subset_span ?_⟩
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs)
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)

theorem embedding_sum_polynomial_family {K L : Type} [Field K] [Field L] [Algebra K L] {d : ℕ}
    (map_polynomial_family_comp : Module.Basis (Fin d) K L) (σ : K →+* ℂ) (i : L →+* ℂ)
    (h_arg_3681 : i.comp (algebraMap K L) = σ) {n : ℕ} (a : Fin n → L) (H : Fin n → ℂ) :
    ∑ l, i (map_polynomial_family_comp l) * ∑ k, σ (map_polynomial_family_comp.repr (a k) l) * H k = ∑ k, i (a k) * H k := by
  have hig : ∀ k, i (a k) = ∑ l, σ (map_polynomial_family_comp.repr (a k) l) * i (map_polynomial_family_comp l) := by
    intro k
    conv_lhs => rw [← map_polynomial_family_comp.sum_repr (a k)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, map_mul, ← h_arg_3681]
    rfl
  simp only [hig, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem linear_independent_of_sum_eq_zero {R N ι : Type} [Ring R] [AddCommGroup N]
    {_m : Module R N} [Fintype ι] {v : ι → N}
    (h : ∀ g : ι → R, ∑ k, g k • v k = 0 → ∀ k, g k = 0) : LinearIndependent R v :=
  (Fintype.linearIndependent_iff (R := R) (v := v)).2 h


end w_arith.AbelianHeights_1
