import OMAReductions.R_OeisA34693_exists_k_stronger_R1_H2_R1
import Mathlib

-- Step OeisA34693.exists_k_stronger.R1.H2.R1.H2: hypothesis H2 of reduction OeisA34693.exists_k_stronger.R1.H2.R1
-- Credit: @timlantin
-- AI-assisted (Claude Code). Reduction OeisA34693.exists_k_stronger.R1.H2.R1 by @Alewawa. The certificate
-- `Nat.gcd N G = 1` with `G = lcm(1, …, 6093)` is reused from our proof of step oeis-a103960.R1.H1; the
-- chunked `decide +kernel` Bool checks follow the style of the merged oeis-a060324.R1.H1 proof (credit @ehsanmok).
-- H2 := ∀ m : ℕ, Odd m → 100000 < m → m ≤ 200000 →
--   ∃ j : ℕ, j ^ 4 < (2 * m) ^ 3 ∧ (2 * m * (j + 1) + 1).Prime

/-!
For each odd `m` in `(100000, 200000]` a Bool checker searches `j = 0, 1, …` (fuel 80) for a `j` with
`j ^ 4 < (2 * m) ^ 3`, `1 < N < 6093 ^ 2` and `Nat.gcd N G = 1`, where `N = 2 * m * (j + 1) + 1` and
`G = lcm(1, …, 6093)`. No witness table is stored. Since every `d ≤ 6093` divides `G` (checked), the
least prime factor of such an `N` exceeds `6093 > √N`, so `N` is prime. The largest `j` needed is 71
(at `m = 170167`) and the largest `N` is 27805969 < 6093 ^ 2. The range is checked in chunks by
`decide +kernel`.
-/

namespace OMA.A34693H2

/-- `lcm(1, …, 6093)`. -/
def G : ℕ := 973088260537301766065563248575413893835350981520242283287952130978896650710485660372457779605274354919257815596611217543849165652684860980060432804265372052610941173160025466742164953452581819270346683946789445686201400414372010154105023077965554585411737474043797227273677999218576372908619479596299464276109325748151222865419520008596826650647315916692890450402628734376107439144466777720674920412925743219140979563742815567495754331712996875942333432918066779891090917245153118910203049064691366770839891751551510334919962997038244691517905638276150743115418103605131365872861961028640003291883376322672091141115191863631647420001977078344031657691944227373705932487203344652516940004521624549375839508104487097204275171230228855232745953205004227210191563525759033492951488856656118419227820385436205412748800222600896674498873907833741017200083499785653889498181586677100209574455457889736791805801329445737651282117985870024740088692030936287823492406131482853090799792430665104683988815583298828350242335708487770340758219011547384125114491812732707439356643615995322808356778303614357852861814403263316025097677917558873315668715176421284233601216808474234192847889496100574125503869825974952303021388476959532824643351410381132194885133284860684250140995886410778491558930990214245623663167270512742923189558810814179011229121337666713336417033430575390218516516545915604074465352171426139092372576155074507903980139643378387655539501927858889793545206639024207565919011587326965231335955880316760866474155069075709011019835988990826918992511312116050254859365620231894729043894496833424475240631694190787120414427486300048361452354664858938430157724936289652828259715794339565443966326868558313289925817587853125174760669478310062777412496123026006034213727688877866531487452710454825038086271274203301887352622924856023855780802706990312016335020754494808299743662519493463894610731362661520862553708828755769415989111017346031225808226895200093570280636998887626564442916836179327304498671542851359734325045091013154821496176158509712883995463304805661477601693075410573390211383373301580048136215613482212849861980761395936418372945735085100442525399851547305173232744528223879931478509347567153856000303281217884608544716099769371030252080157186495097895734939207137818372982922378261951520691080646713920125986345740427087495541489596354104469533362227423697917748397333885647926988552243302603290854676838654431459775700309324838480384047387141664626201223010227446634604772016699014113454310008611597550058485150816151708578494892476536965543401646760293458505955874333564127785869885206259608990540610563189610803221154444800000

/-- `1, …, f` all divide `G`. -/
def gm : ℕ → Bool
  | 0 => true
  | f + 1 => Nat.beq (G % (f + 1)) 0 && gm f

theorem gm_spec : ∀ f, gm f = true → ∀ d, 0 < d → d ≤ f → d ∣ G := by
  intro f
  induction f with
  | zero => intro _ d h1 h2; omega
  | succ f ih =>
    intro h d h1 h2
    simp only [gm, Bool.and_eq_true, Nat.beq_eq] at h
    rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · subst h2; exact Nat.dvd_of_mod_eq_zero h.1
    · exact ih h.2 d h1 (by omega)

set_option maxRecDepth 100000 in
theorem gm_ok : gm 6093 = true := by decide +kernel

theorem dvd_G {d : ℕ} (h0 : 0 < d) (h : d ≤ 6093) : d ∣ G := gm_spec 6093 gm_ok d h0 h

theorem prime_of_gcd {n : ℕ} (h1 : 1 < n) (hlt : n < 6093 * 6093) (hg : Nat.gcd n G = 1) :
    n.Prime := by
  by_contra hnp
  have hmf := Nat.minFac_sq_le_self (by omega) hnp
  have hpr := Nat.minFac_prime (show n ≠ 1 by omega)
  have h2 := hpr.two_le
  have hlt' : n.minFac < 6093 := by
    by_contra hc
    have hc' : 6093 ≤ n.minFac := Nat.le_of_not_lt hc
    nlinarith
  have hd : n.minFac ∣ Nat.gcd n G :=
    Nat.dvd_gcd (Nat.minFac_dvd n) (dvd_G (by omega) (by omega))
  rw [hg] at hd
  have := Nat.le_of_dvd one_pos hd
  omega

/-- The target property for one `m`. -/
def P (m : ℕ) : Prop := ∃ j : ℕ, j ^ 4 < (2 * m) ^ 3 ∧ (2 * m * (j + 1) + 1).Prime

/-- `j` works for `m`, certified by the gcd test. -/
def ok (m j : ℕ) : Bool :=
  Nat.blt (j ^ 4) ((2 * m) ^ 3) && Nat.blt 1 (2 * m * (j + 1) + 1) &&
    Nat.blt (2 * m * (j + 1) + 1) (6093 * 6093) && Nat.beq (Nat.gcd (2 * m * (j + 1) + 1) G) 1

theorem ok_spec {m j : ℕ} (h : ok m j = true) : P m := by
  simp only [ok, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨j, h1, prime_of_gcd h2 h3 h4⟩

/-- Search `j, j+1, …` with fuel. -/
def findJ (m : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | j, f + 1 => ok m j || findJ m (j + 1) f

theorem findJ_spec (m : ℕ) : ∀ f j, findJ m j f = true → P m := by
  intro f
  induction f with
  | zero => intro j h; simp [findJ] at h
  | succ f ih =>
    intro j h
    simp only [findJ, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ok_spec h
    · exact ih (j + 1) h

/-- `m, m+2, …, m+2(n-1)` all pass. -/
def chk : ℕ → ℕ → Bool
  | _, 0 => true
  | m, n + 1 => findJ m 0 80 && chk (m + 2) n

theorem chk_spec : ∀ n m, chk m n = true → ∀ k, k < n → P (m + 2 * k) := by
  intro n
  induction n with
  | zero => intro m _ k hk; omega
  | succ n ih =>
    intro m h k hk
    simp only [chk, Bool.and_eq_true] at h
    cases k with
    | zero => exact findJ_spec m 80 0 h.1
    | succ k =>
      have := ih (m + 2) h.2 k (by omega)
      rwa [show m + 2 * (k + 1) = m + 2 + 2 * k by ring]

theorem join {m a b : ℕ} (ha : ∀ k, k < a → P (m + 2 * k))
    (hb : ∀ k, k < b → P (m + 2 * a + 2 * k)) : ∀ k, k < a + b → P (m + 2 * k) := by
  intro k hk
  by_cases h : k < a
  · exact ha k h
  · have := hb (k - a) (by omega)
    rwa [show m + 2 * a + 2 * (k - a) = m + 2 * k by omega] at this

set_option maxRecDepth 100000 in
theorem ok0 : chk 100001 5000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok1 : chk 110001 5000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok2 : chk 120001 5000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok3 : chk 130001 5000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok4 : chk 140001 5000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok5 : chk 150001 5000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok6 : chk 160001 5000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok7 : chk 170001 5000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok8 : chk 180001 5000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok9 : chk 190001 5000 = true := by decide +kernel

theorem allP : ∀ k, k < 50000 → P (100001 + 2 * k) := by
  have r0 := chk_spec _ _ ok0
  have r1 := join r0 (by simpa using chk_spec _ _ ok1)
  have r2 := join r1 (by simpa using chk_spec _ _ ok2)
  have r3 := join r2 (by simpa using chk_spec _ _ ok3)
  have r4 := join r3 (by simpa using chk_spec _ _ ok4)
  have r5 := join r4 (by simpa using chk_spec _ _ ok5)
  have r6 := join r5 (by simpa using chk_spec _ _ ok6)
  have r7 := join r6 (by simpa using chk_spec _ _ ok7)
  have r8 := join r7 (by simpa using chk_spec _ _ ok8)
  have r9 := join r8 (by simpa using chk_spec _ _ ok9)
  simpa using r9

end OMA.A34693H2

theorem OMA.solution : OMA.R_OeisA34693_exists_k_stronger_R1_H2_R1.H2 := by
  intro m hodd h1 h2
  obtain ⟨t, rfl⟩ := hodd
  have := OMA.A34693H2.allP (t - 50000) (by omega)
  rwa [show 100001 + 2 * (t - 50000) = 2 * t + 1 by omega] at this
