# Cryptographic Timestamp Proof — paper_symmetric-powers-cm-joint-sato-tate (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_symmetric-powers-cm-joint-sato-tate (v2)`
- **Proof Package Generated:** `2026-12-23 14:36:14 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `5672be97663dfa193360e87824c4813a64a87d5f269f393287b4e917ce645189`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 14:36:06 UTC** (signed by DigiCert, serial `0xC52368ACCCC348C5B438C8CAEEF7A629`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 14:36 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `symmetric_powers_cm_joint_sato_tate_v2_frozen.pdf` | 633,745 | `5b16f06c80ad23c81be5f1f5e37399068196c5fecce8fd9946c6bdeab9d26e9e` |
| `symmetric_powers_cm_joint_sato_tate_v2_source.zip` | 43,528 | `5577f0458ddb247598bf2bd600a70c5d9b0426db3c1b3ab4c28b3a4e6f417c62` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `5672be97663dfa193360e87824c4813a64a87d5f269f393287b4e917ce645189`) at **`2026-12-23 14:36:06 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `symmetric_powers_cm_joint_sato_tate_v2_frozen.pdf.tsr` certifies `symmetric_powers_cm_joint_sato_tate_v2_frozen.pdf` (SHA-256 `5b16f06c80ad23c81be5f1f5e37399068196c5fecce8fd9946c6bdeab9d26e9e`) at **`2026-12-23 14:36:06 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `5672be97663dfa193360e87824c4813a64a87d5f269f393287b4e917ce645189`) — **Pending Bitcoin confirmation — submitted 2026-12-23 14:36 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `symmetric_powers_cm_joint_sato_tate_v2_frozen.pdf.ots` certifies `symmetric_powers_cm_joint_sato_tate_v2_frozen.pdf` (SHA-256 `5b16f06c80ad23c81be5f1f5e37399068196c5fecce8fd9946c6bdeab9d26e9e`) — **Pending Bitcoin confirmation — submitted 2026-12-23 14:36 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25568593
- **GitHub:** https://github.com/david44hello/paper_symmetric-powers-cm-joint-sato-tate/tree/v2
- **Wayback Machine** (`https://zenodo.org/records/25568593`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_symmetric-powers-cm-joint-sato-tate/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_symmetric-powers-cm-joint-sato-tate`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `symmetric_powers_cm_joint_sato_tate_v2_frozen.pdf` and `symmetric_powers_cm_joint_sato_tate_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
