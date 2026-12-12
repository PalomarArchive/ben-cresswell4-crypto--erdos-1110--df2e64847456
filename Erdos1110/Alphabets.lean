module

public import Erdos1110.Certificates
public import Erdos1110.Profiles

@[expose] public section

section PriceAlphabetPair

/-!
# Paying for both schedules and the binary switch

Choose the fixed step to be the period in the seed. The strict menu
price pays its full cost. The surplus of the sum of the two prices
over one lets us make the two profile costs small simultaneously.
-/

open Real

namespace Erdos1110.Menu

variable {p q A a B b r s t u : ℕ} {d e ε : ℝ}

theorem priced_alphabet (seed : MenuSeed p q A a s t) (hd : 0 < d) (hd' : d < 1)
    (core : CoreMenus p q A a d) (hε : 0 < ε) :
    ∃ (G : GridAlphabet p q) (K : ℕ), G.Priced K s d ∧ log 2/G.u < ε := by
  let C := max (log 2/ε) (d*(t*log p)+log 2)
  obtain ⟨h,w,k,D,hw,hk,hD,cap,bal,pair,fast,hC,price⟩ := core_patch seed hd core C
  have hne : D.Nonempty := by
    obtain ⟨v,hv,_⟩ := pair
    exact ⟨v,hv⟩
  let G : GridAlphabet p q := {
    h := h, step := t, w := w, A := A, D := D
    hp := seed.hp, hq := seed.hq, width := hw, tall := seed.hr
    posA := Nat.zero_lt_of_lt seed.hA, dvdQ := hD.width, expands := hD.drift
    nonempty := hne, small := cap, boxes := hD.box, units := hD.unit seed
    balanced := ⟨k,p^h*a,bal⟩ }
  have he : G.u = Price.physicalDrift p q h w := G.u_eq
  refine ⟨G,k,⟨hd,hd',hk,fast,seed.hB,seed.period.of_mul_right (q^s),
    ⟨a,seed.ha,bal⟩,pair,?_⟩,?_⟩
  · have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
    rw [he, Real.log_div hk'.ne' (by norm_num)]
    change d*(Price.physicalDrift p q h w + t*log p) ≤ log (k:ℝ) - log 2
    have hc : d*(t*log p)+log 2 ≤ C := le_max_right _ _
    linarith
  · rw [div_lt_iff₀ G.u_pos, mul_comm ε, he]
    exact (div_lt_iff₀ hε).mp ((le_max_left _ _).trans_lt hC)

theorem priced_pair (seed : MenuSeed p q A a s t) (seed' : MenuSeed q p B b r u)
    (hd : 0 < d) (hd' : d < 1) (he : 0 < e) (he' : e < 1) (hsum : 1 < d+e)
    (core : CoreMenus p q A a d) (core' : CoreMenus q p B b e) :
    PricedAlphabets p q r s := by
  have hε : 0 < (d+e-1)/12 := by linarith
  obtain ⟨G,K,hG,hg⟩ := priced_alphabet seed hd hd' core hε
  obtain ⟨H,L,hH,hh⟩ := priced_alphabet seed' he he' core' hε
  exact ⟨G,H,K,L,d,e,hG,hH,by linarith⟩

end Erdos1110.Menu

end PriceAlphabetPair

section PriceInputs

/-! The two concrete pairs of priced alphabets from the native fibre
bounds. The scalar prices, arithmetic seeds and both adaptive selections
are discharged inside this implication. -/

namespace Erdos1110

theorem paired_prices.priced {p q A a B b r s t u : ℕ} (h : paired_prices p q)
    (seed : MenuSeed p q A a s t) (seed' : MenuSeed q p B b r u)
    (hp : ∀ w : ℕ, 0 < w → UniformTransport (p^w))
    (hq : ∀ w : ℕ, 0 < w → UniformTransport (q^w)) :
    PricedAlphabets p q r s := by
  obtain ⟨d,e,hd,hd',he,he',hsum,menu,menu'⟩ := h
  exact Menu.priced_pair seed seed' hd hd' he he' hsum
    (Menu.core_menus seed hd menu hq) (Menu.core_menus seed' he menu' hp)

theorem priced_29 (h₂ : ∀ w : ℕ, 0 < w → UniformTransport (2^w))
    (h₉ : ∀ w : ℕ, 0 < w → UniformTransport (9^w)) :
    PricedAlphabets 2 9 3 1 :=
  paired_prices_29.priced seed29 seed92 h₂ h₉

theorem priced_35 (h₃ : ∀ w : ℕ, 0 < w → UniformTransport (3^w))
    (h₅ : ∀ w : ℕ, 0 < w → UniformTransport (5^w)) :
    PricedAlphabets 3 5 1 1 :=
  paired_prices_35.priced seed35 seed53 h₃ h₅

end Erdos1110

end PriceInputs

section PriceClosed

/-! Concrete grid alphabets for both orientations of both pairs. -/

namespace Erdos1110

theorem priced_alphabets_29 : PricedAlphabets 2 9 3 1 :=
  priced_29 (uniformTransport_pow (q := 2) ⟨2,1,by decide,rfl⟩ (by decide))
    (uniformTransport_pow (q := 9) ⟨3,2,by decide,rfl⟩ (by decide))

theorem priced_alphabets_35 : PricedAlphabets 3 5 1 1 :=
  priced_35 (uniformTransport_pow (q := 3) ⟨3,1,by decide,rfl⟩ (by decide))
    (uniformTransport_pow (q := 5) ⟨5,1,by decide,rfl⟩ (by decide))

end Erdos1110

end PriceClosed

section ExtraMenuPair

/-!
# Separating seed width from the final marginal exponent

A wider seed can be needed to fit the two terminal digits. Once the menu
is constructed, the only condition on the exponent used by the grid is
that its row power be divisible by the class modulus.
-/

open Real

namespace Erdos1110.Menu

variable {p q A a B b r s t t' u u' : ℕ} {d ε : ℝ}

theorem priced_alphabet_of_dvd (seed : MenuSeed p q A a t u)
    (hA : A ∣ q^s) (hd : 0 < d) (hd' : d < 1)
    (core : CoreMenus p q A a d) (hε : 0 < ε) :
    ∃ (G : GridAlphabet p q) (K : ℕ), G.Priced K s d ∧ log 2/G.u < ε := by
  let C := max (log 2/ε) (d*(u*log p)+log 2)
  obtain ⟨h,w,k,D,hw,hk,hD,cap,bal,pair,fast,hC,price⟩ := core_patch seed hd core C
  have hne : D.Nonempty := by
    obtain ⟨v,hv,_⟩ := pair
    exact ⟨v,hv⟩
  let G : GridAlphabet p q := {
    h := h, step := u, w := w, A := A, D := D
    hp := seed.hp, hq := seed.hq, width := hw, tall := seed.hr
    posA := Nat.zero_lt_of_lt seed.hA, dvdQ := hD.width, expands := hD.drift
    nonempty := hne, small := cap, boxes := hD.box, units := hD.unit seed
    balanced := ⟨k,p^h*a,bal⟩ }
  have he : G.u = Price.physicalDrift p q h w := G.u_eq
  refine ⟨G,k,⟨hd,hd',hk,fast,hA,seed.period.of_mul_right (q^t),
    ⟨a,seed.ha,bal⟩,pair,?_⟩,?_⟩
  · have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
    rw [he, Real.log_div hk'.ne' (by norm_num)]
    change d*(Price.physicalDrift p q h w + u*log p) ≤ log (k:ℝ) - log 2
    have hc : d*(u*log p)+log 2 ≤ C := le_max_right _ _
    linarith only [price,hc]
  · rw [div_lt_iff₀ G.u_pos, mul_comm ε, he]
    exact (div_lt_iff₀ hε).mp ((le_max_left _ _).trans_lt hC)

theorem priced_pair_of_dvd (h : paired_prices p q)
    (seed : MenuSeed p q A a t u) (seed' : MenuSeed q p B b t' u')
    (hA : A ∣ q^s) (hB : B ∣ p^r)
    (hp : Native.RowPower p) (hq : Native.RowPower q) :
    PricedAlphabets p q r s := by
  obtain ⟨d,e,hd,hd',he,he',hsum,menu,menu'⟩ := h
  have hε : 0 < (d+e-1)/12 := by linarith only [hsum]
  obtain ⟨G,K,hG,hg⟩ := priced_alphabet_of_dvd seed hA hd hd'
    (core_menus seed hd menu (uniformTransport_pow hq seed.hq)) hε
  obtain ⟨H,L,hH,hh⟩ := priced_alphabet_of_dvd seed' hB he he'
    (core_menus seed' he menu' (uniformTransport_pow hp seed.hp)) hε
  exact ⟨G,H,K,L,d,e,hG,hH,by linarith only [hg,hh]⟩

end Erdos1110.Menu

end ExtraMenuPair

section ExtraPriceClosed

/-! Priced alphabets for the three remaining pairs of bases. -/

namespace Erdos1110

theorem priced_alphabets_25 : PricedAlphabets 2 5 2 1 :=
  Menu.priced_pair_of_dvd paired_prices_25 seed25 seed52 (by decide) (by decide)
    ⟨2,1,by decide,rfl⟩ ⟨5,1,by decide,rfl⟩

theorem priced_alphabets_27 : PricedAlphabets 2 7 4 1 :=
  Menu.priced_pair_of_dvd paired_prices_27 seed27 seed72 (by decide) (by decide)
    ⟨2,1,by decide,rfl⟩ ⟨7,1,by decide,rfl⟩

theorem priced_alphabets_34 : PricedAlphabets 3 4 1 2 :=
  Menu.priced_pair_of_dvd paired_prices_34 seed34 seed43 (by decide) (by decide)
    ⟨3,1,by decide,rfl⟩ ⟨2,2,by decide,rfl⟩

end Erdos1110

end ExtraPriceClosed
