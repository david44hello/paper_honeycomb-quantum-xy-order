# Cryptographic Timestamp Proof — paper_honeycomb-quantum-xy-order (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_honeycomb-quantum-xy-order (v4)`
- **Proof Package Generated:** `2026-12-24 04:06:19 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `49d521c01e81583b5f6de73175a851570dbbfe77b22038c147b27b4a72dc396c`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 04:06:13 UTC** (signed by DigiCert, serial `0x3F11313F15678DCC58C1121BF34BB47A`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 04:06 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `goel_honeycomb_xxz_v4.pdf` | 895,230 | `d0872251a9889e30071df1f401cb0163e28e9eef995143af7f053a84a8566d4b` |
| `goel_honeycomb_xxz_v4.tex` | 169,596 | `519392fd3ab9be8753ef57b069f62709f18cc747cb328bdbcaa43838705e0a9a` |
| `goel_honeycomb_xxz_v4_source.zip` | 53,982 | `0996f036518f7ed9340a7730c2e95dfb42b5db109e4930b1c419ff30e256ff76` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `49d521c01e81583b5f6de73175a851570dbbfe77b22038c147b27b4a72dc396c`) at **`2026-12-24 04:06:13 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `goel_honeycomb_xxz_v4.pdf.tsr` certifies `goel_honeycomb_xxz_v4.pdf` (SHA-256 `d0872251a9889e30071df1f401cb0163e28e9eef995143af7f053a84a8566d4b`) at **`2026-12-24 04:06:13 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `49d521c01e81583b5f6de73175a851570dbbfe77b22038c147b27b4a72dc396c`) — **Pending Bitcoin confirmation — submitted 2026-12-24 04:06 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `goel_honeycomb_xxz_v4.pdf.ots` certifies `goel_honeycomb_xxz_v4.pdf` (SHA-256 `d0872251a9889e30071df1f401cb0163e28e9eef995143af7f053a84a8566d4b`) — **Pending Bitcoin confirmation — submitted 2026-12-24 04:06 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25452021
- **GitHub:** https://github.com/david44hello/paper_honeycomb-quantum-xy-order/tree/v4
- **Wayback Machine** (`https://zenodo.org/records/25452021`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_honeycomb-quantum-xy-order/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_honeycomb-quantum-xy-order`): `unavailable` (Best-effort ping did not complete within 6s (URLError: <urlopen error _ssl.c:984: The handshake operation timed out>))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `goel_honeycomb_xxz_v4.pdf` and `goel_honeycomb_xxz_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
